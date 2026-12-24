'use strict';
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const vm = require('node:vm');
const Core = require('../proof_core');
const State = require('../proof_state');
const Eye = require('../eye_core');
const Composition = require('../proof_composition');
const Certificate = require('../proof_certificate');
const Cases = require('../proof_cases');
const Extreme = require('../proof_eye_extreme');
const Prefix = require('../proof_eye_prefix');
const PrefixView = require('../proof_eye_prefix_view');
const View = require('../proof_view');

// This sidecar registry models the intended production replacement: the new
// prefix atom takes the place of bool.eye-visible-fill-safe, so the two safe
// atoms are never registered together. Public property theories are retained.
const baseRegistry = Composition.createRegistry();
const operators = { ...baseRegistry.operators };
delete operators[Extreme.OP_FILL_SAFE];
operators[Prefix.OP_PREFIX_SAFE] = Prefix.operators[Prefix.OP_PREFIX_SAFE];
const registry = Object.freeze({
  ...baseRegistry,
  operators: Object.freeze(operators),
});
const runtime = Certificate.createRuntime(registry);
const SEARCH = Object.freeze({
  ms: 1500,
  work: 4000,
  checks: 512,
  maxStates: 16,
  maxDepth: 0,
  propagationWork: 0,
  avoidRefutation: true,
});
const names = ['e5-11045-r0', 'e-prefix-promoted'];
const same = (a, b) => JSON.stringify(a) === JSON.stringify(b);
const plain = value => String(value).replace(/<[^>]*>/g, '');

function context(board) {
  const N = board.rows.length;
  assert(Core.validRows(N, board.rows));
  const facts = Array.from(Core.parseRows(N, board.rows));
  const clues = (board.clues || []).map(clue => ({ ...clue }));
  assert(Core.validTarget(board.target, N * N));
  assert.equal(Core.clueEvidenceError(N, board.rows, facts, clues,
    false, false, false, false, { e: true }), null);
  assert.equal(facts[board.target.cell], -1);
  return {
    N,
    n: N * N,
    rows: board.rows.slice(),
    e: board.e === true,
    clues,
    facts,
    adj: Core.buildAdj(N),
    target: { ...board.target },
    version: 2,
  };
}

function replay(ctx, initial, node, target) {
  return runtime.replayNode(ctx, node, State.createState(ctx, initial, {
    scope: 'root', version: 2,
  }), { type: 'goal', target }, []);
}

// Cases drives this same production generator for every fixture. No fixture
// supplies a clue choice, ray, prefix or claim list.
function generateOperators(ctx, state, objective, session) {
  const iterator = Prefix.generate(ctx, State.snapshot(state));
  const record = session.register({ type: 'e-visible-prefix', clueWork: Prefix.CLUE_WORK });
  let closed = false;
  return {
    close(reason = 'consumer-close') {
      if (closed) return;
      closed = true;
      iterator.return?.();
      record.stopReason = reason;
    },
    advance(slice) {
      if (closed) return { status: 'done' };
      if (!session.take(1, 0, slice)) return { status: 'paused' };
      const next = iterator.next();
      if (next.done) {
        record.exhausted = true;
        this.close('done');
        return { status: 'done' };
      }
      return {
        status: 'candidate',
        candidate: {
          steps: [next.value],
          provider: 'composition',
          variant: next.value.op,
        },
      };
    },
  };
}

// Ordinary eight-neighbour conflict readers do not implement [E].
function createConflictHandle(ctx, state, session) {
  const record = session.register({ type: 'e-prefix-no-conflicts' });
  record.exhausted = true;
  return { advance: () => ({ status: 'done' }), close() {} };
}

const services = Object.freeze({
  ...runtime,
  generateOperators,
  createConflictHandle,
});

function search(ctx, initial, target) {
  return Cases.generateProof(ctx, Array.from(initial), target, SEARCH, services);
}

function find(ctx, initial, target) {
  const found = search(ctx, initial, target);
  assert.equal(found.status, 'proved', 'Cases.generateProof 未找到 E 前缀证书');
  assert.equal(found.node.direct, true);
  const checked = replay(ctx, initial, found.node, target);
  assert.equal(checked.status, 'proved', checked.error);
  assert.equal(checked.trace.assumptions.length, 0);
  assert(checked.trace.steps.every(entry => entry.children.length === 0));
  return found.node;
}

function rejected(ctx, initial, root, atom, message) {
  assert.equal(runtime.inspectOperator(ctx, State.createState(ctx, initial, {
    scope: 'root', version: 2,
  }), atom.step), null, message);
  assert.notEqual(search(ctx, initial, ctx.target).status, 'proved',
    '撤去关键前提后生产搜索仍不宜推出该目标');
}

function oppositeModel(ctx, mines) {
  // Complete only the ray variables. Non-ray unknowns may be chosen safe
  // because an [E] clue never reads them.
  const board = Uint8Array.from(ctx.facts, value => value === 1 ? 1 : 0);
  for (const cell of mines) {
    if (ctx.facts[cell] === 0) return false;
    board[cell] = 1;
  }
  return Eye.clue(board, ctx.N, ctx.clues[0].cell) === ctx.clues[0].value;
}

function checkCard(ctx, checked, atom) {
  const original = structuredClone(atom);
  const rendered = PrefixView.render(ctx, checked.trace);
  assert.equal(rendered.cards.length, 1);
  const built = rendered.items[0], card = built.card, info = built.analysis;
  assert.deepEqual(atom, original, '图卡适配器不能改写重放记录');
  assert.deepEqual(card.after, atom.after);
  assert.deepEqual(info.conclusions, atom.step.claims.map(claim => claim.prop.body));
  assert.equal(card.opts.letters.get(ctx.target.cell), 'A', '目标必须单列字母 A');
  assert.equal(card.opts.clueBadges.get(atom.step.args.clue.cell), '①', '线索必须编号');
  for (const { cell } of info.conclusions) {
    assert.equal(card.opts.regionColors.get(cell), 'blue', '结论格必须使用同一组色');
  }
  assert.deepEqual(card.references.clues, [ctx.clues[0].cell]);
  assert.match(plain(card.title), /全为空|为空/);
  assert.doesNotMatch(plain(card.title), /[？?]|怎么|如何|计数|扣减/);
  assert.match(rendered.text, /\[E\]/);
  assert.match(rendered.text, /线索 ①/);
  assert.doesNotMatch(rendered.text,
    /前缀|射线|名额|容量|份雷计数|联立|枚举|假设|反证|分类|undefined|NaN|\u0001|\u0002/);
  assert.doesNotMatch(rendered.html,
    /名额|容量|份雷计数|联立|枚举|假设|反证|分类|undefined|NaN|\u0001|\u0002/);
  assert.match(rendered.html, /peye-prefix-card/);
  assert.match(rendered.html, /class="pfig"/);
  assert.match(rendered.html,
    /<a class="proof-wiki-link" href="proof-wiki\.html#e-visible-prefix" target="_blank" rel="noopener noreferrer">一条方向上必须看见的空格<\/a>/);
  assert.match(rendered.text, /这条方向上的规律见一条方向上必须看见的空格。/);

  const corruptAfter = structuredClone(atom);
  corruptAfter.after[ctx.target.cell] = 1 - ctx.target.value;
  assert.throws(() => PrefixView.render(ctx, corruptAfter), /E 前缀图卡/);
  const corruptReads = structuredClone(atom);
  corruptReads.reads.pop();
  assert.throws(() => PrefixView.render(ctx, corruptReads), /读取记录/);
  const corruptStep = structuredClone(atom);
  corruptStep.step.claims[0].prop.body.val = 1;
  assert.throws(() => PrefixView.render(ctx, corruptStep), /E 前缀图卡/);
  assert.throws(() => PrefixView.render({ ...ctx, e: false }, checked.trace), /E 前缀图卡/);
  return { info, card, result: rendered };
}

function checkPattern(pattern) {
  const ctx = context(pattern.board);
  const root = pattern.find(ctx, ctx.facts, ctx.target);
  const checked = replay(ctx, ctx.facts, root, ctx.target);
  assert.equal(checked.status, 'proved', checked.error);
  const used = runtime.directGoalSteps(checked.trace, ctx.target);
  assert.equal(used.length, 1, '两个前缀样例都应由一张原子卡收束');
  const atom = used[0];
  assert.equal(root.steps.length, 1);
  assert.equal(atom.step.op, pattern.op);
  assert.deepEqual(pattern.uses, [pattern.op]);
  assert.deepEqual(atom.step.args.clue, {
    cell: ctx.clues[0].cell, value: ctx.clues[0].value,
  });
  assert.equal(atom.step.premises.length, 0);
  assert.equal(atom.before[ctx.target.cell], -1);
  assert.equal(atom.after[ctx.target.cell], ctx.target.value);
  assert.deepEqual(atom.step.claims.map(claim => claim.prop.body), pattern.expected);

  const info = Prefix.analyze(ctx, { st: ctx.facts, facts: [], scope: 'root', version: 2 },
    atom.step.args.clue);
  assert(info);
  assert.deepEqual(info.claims, pattern.expected.map(item => item.cell));
  assert.deepEqual(atom.reads, Prefix.check(ctx,
    { st: ctx.facts, facts: [], scope: 'root', version: 2 },
    { step: atom.step, claims: atom.step.claims, premises: [] }).reads);
  const allReads = new Set(atom.reads.map(read => read.cell));
  assert(allReads.has(ctx.clues[0].cell));
  assert(!allReads.has(10) && !allReads.has(24), '其他数字只作安全事实，不能进入读取链');
  assert(!atom.reads.some(read => read.val === -1 && !info.claims.includes(read.cell) &&
    !info.directions.some(d => d.visible.includes(read.cell))));

  // A subset of the genuinely forced unknown cells is still a valid atom.
  const subset = structuredClone(atom.step);
  subset.claims = subset.claims.filter(claim => claim.prop.body.cell === ctx.target.cell);
  subset.claims[0].id = 1;
  assert(runtime.inspectOperator(ctx, State.createState(ctx, ctx.facts, {
    scope: 'root', version: 2,
  }), subset), '合法的目标子集应被接受');

  // The rule reads no total, no adjacency table and no other displayed numbers.
  const noTotal = new Proxy(ctx, {
    get(object, key) {
      assert.notEqual(key, 'total', 'E 前缀原子不得读取总雷数');
      return object[key];
    },
  });
  const noAdj = { ...ctx, adj: [] };
  const otherDigits = {
    ...ctx,
    rows: ctx.rows.map((row, r) => r === 2 ? '8....' : r === 4 ? '....1' : row),
  };
  for (const variant of [noTotal, noAdj, otherDigits]) {
    assert(Prefix.operators[pattern.op].check(variant,
      { st: ctx.facts, facts: [], scope: 'root', version: 2 },
      { step: atom.step, claims: atom.step.claims, premises: [] }));
    assert([...Prefix.operators[pattern.op].generate(variant,
      { st: ctx.facts, facts: [], scope: 'root', version: 2 },
      { type: 'goal', target: ctx.target })].some(step => same(
      step.claims.map(claim => claim.prop.body), pattern.expected)));
  }

  // Every acceptance boundary is checked against the independent state.
  const state = State.createState(ctx, ctx.facts, { scope: 'root', version: 2 });
  for (const mutate of [
    step => { step.kind = 'derive'; },
    step => { step.op = 'bool.eye-visible-fill-safe'; },
    step => { step.args.rays = Eye.rays(ctx.N, ctx.clues[0].cell); },
    step => { step.args.clue.value += 1; },
    step => { step.premises = [{ kind: 'clue', cell: ctx.clues[0].cell }]; },
    step => { step.claims[0].prop.body.val = 1; },
    step => { step.claims[0].prop.body.cell = ctx.N * ctx.N - 1; },
    step => { step.claims.push(structuredClone(step.claims[0])); },
    step => { step.claims[0].prop = { theory: 'count', body: {
      cells: pattern.expected.map(item => item.cell), side: 'exact', value: 0,
    } }; },
  ]) {
    const forged = structuredClone(atom.step);
    mutate(forged);
    assert.equal(runtime.inspectOperator(ctx, state, forged), null);
  }
  for (const invalid of [
    { ...ctx, e: false },
    { ...ctx, clues: [] },
    { ...ctx, clues: [ctx.clues[0], { ...ctx.clues[0] }] },
    { ...ctx, clues: [{ ...ctx.clues[0], value: ctx.clues[0].value + 1 }] },
  ]) assert.equal(Prefix.analyze(invalid,
    { st: ctx.facts, facts: [], scope: 'root', version: 2 }, ctx.clues[0]), null);
  const badRows = { ...ctx, rows: ctx.rows.slice() };
  const clueCell = ctx.clues[0].cell;
  const clueChar = [...badRows.rows[Math.floor(clueCell / ctx.N)]];
  clueChar[clueCell % ctx.N] = String(ctx.clues[0].value + 1);
  badRows.rows[Math.floor(clueCell / ctx.N)] = clueChar.join('');
  assert.equal(Prefix.analyze(badRows,
    { st: ctx.facts, facts: [], scope: 'root', version: 2 }, ctx.clues[0]), null);
  const unknownClue = ctx.facts.slice();
  unknownClue[clueCell] = -1;
  assert.equal(Prefix.analyze(ctx,
    { st: unknownClue, facts: [], scope: 'root', version: 2 }, ctx.clues[0]), null);

  // Withdraw the key premise: the old reading, or the flag that cuts a second
  // ray. The old step is rejected, search stops, and an opposite-target model
  // remains compatible with both [E] and all remaining board facts.
  const changed = structuredClone(pattern.board);
  pattern.reject.change(changed);
  assert.notDeepEqual(changed, pattern.board);
  const reduced = context(changed);
  rejected(reduced, reduced.facts, root, atom, '撤去关键前提后旧证书必须被拒绝');
  const reducedInfo = Prefix.analyze(reduced, {
    st: reduced.facts, facts: [], scope: 'root', version: 2,
  }, reduced.clues[0]);
  assert(reducedInfo && !reducedInfo.claims.includes(ctx.target.cell),
    '撤去关键前提后，目标格不再属于当前必要前缀');
  assert.equal(oppositeModel(reduced, pattern.reject.oppositeMines), true,
    '撤去关键前提后必须存在目标为雷且读数满足的完整模型');

  const shown = checkCard(ctx, checked, atom);
  return {
    ops: used.map(entry => entry.step.op),
    info,
    title: plain(shown.card.title),
    text: shown.result.text,
  };
}

function checkReplacementAndCore() {
  assert(!registry.operators[Extreme.OP_FILL_SAFE], '新原子应替代旧 maxfill，不能重复登记');
  assert(registry.operators[Prefix.OP_PREFIX_SAFE]);
  assert(registry.operators[Extreme.OP_END_MINE], '极端最小值原子是另一条结论，应保留');

  // The old maximum-visible cases are the boundary where every ray has
  // required = maxVisible. The new atom must produce exactly the old claims.
  for (const name of ['e-extreme-max-original', 'e-extreme-max-promoted']) {
    const pattern = require('./' + name);
    const ctx = context(pattern.board);
    const old = Extreme.analyze(ctx, {
      st: ctx.facts, facts: [], scope: 'root', version: 2,
    }, ctx.clues[0]);
    const next = Prefix.analyze(ctx, {
      st: ctx.facts, facts: [], scope: 'root', version: 2,
    }, ctx.clues[0]);
    assert.deepEqual(next.claims, old.safeCells,
      '读数等于最大可见数时，新前缀规则必须给出旧 maxfill 的同一组空格');
  }

  // Render the two former maxfill fixtures through the replacement view. Both
  // cards must expose the direction maxima, the forced prefix and the target
  // cell in prose that can still be checked directly against the board.
  const oldCardExpectations = {
    'e-extreme-max-original': {
      claims: [1, 2, 3, 6],
      lines: [
        '下方到盘边共有 2 格。',
        '右方到盘边共有 2 格。',
        '不看下方时，数字自己，加上上方、左方、右方能看到的格子，合起来最多只有 3 格。',
        '线索 ①的读数是 5，所以下方最前面的 2 格必须被看见',
        '线索 ①的读数是 5，所以右方最前面的 2 格必须被看见',
        '这些新空格都在蓝区中，A也是其中一格，所以A为空。',
      ],
    },
    'e-extreme-max-promoted': {
      claims: [1, 4, 8, 12],
      lines: [
        '下方到盘边共有 3 格。',
        '右方到已知雷B之前最多看到 1 格。',
        '不看下方时，数字自己，加上上方、左方、右方能看到的格子，合起来最多只有 2 格。',
        '线索 ①的读数是 5，所以下方最前面的 3 格必须被看见',
        '线索 ①的读数是 5，所以右方最前面的 1 格必须被看见',
        '这些新空格都在蓝区中，A也是其中一格，所以A为空。',
      ],
    },
  };
  for (const [name, expected] of Object.entries(oldCardExpectations)) {
    const pattern = require('./' + name);
    const ctx = context(pattern.board);
    const node = find(ctx, ctx.facts, ctx.target);
    const checked = replay(ctx, ctx.facts, node, ctx.target);
    assert.equal(checked.status, 'proved', checked.error);
    const used = runtime.directGoalSteps(checked.trace, ctx.target);
    assert.equal(used.length, 1);
    assert.equal(used[0].step.op, Prefix.OP_PREFIX_SAFE,
      '旧 maxfill 样例替换后必须由新前缀原子收束');
    assert.deepEqual(used[0].step.claims.map(claim => claim.prop.body),
      expected.claims.map(cell => ({ cell, val: 0 })));

    const rendered = PrefixView.render(ctx, checked.trace);
    assert.equal(rendered.cards.length, 1);
    const card = rendered.cards[0];
    assert.equal(plain(card.title), '蓝区全为空');
    assert.equal(card.opts.letters.get(ctx.target.cell), 'A');
    assert.equal(card.opts.clueBadges.get(ctx.clues[0].cell), '①');
    for (const cell of expected.claims)
      assert.equal(card.opts.regionColors.get(cell), 'blue');
    assert.match(rendered.text, /\[E\] 数字格自己算 1 格/);
    for (const line of expected.lines) assert(rendered.text.includes(line),
      `${name} 的旧 maxfill 文本应可直接核对：${line}`);
    assert.doesNotMatch(rendered.text,
      /前缀|射线|名额|容量|份雷计数|联立|枚举|假设|反证|分类|undefined|NaN|\u0001|\u0002/);
    assert.match(rendered.html,
      /<a class="proof-wiki-link" href="proof-wiki\.html#e-visible-prefix" target="_blank" rel="noopener noreferrer">一条方向上必须看见的空格<\/a>/);
    assert.match(rendered.text, /这条方向上的规律见一条方向上必须看见的空格。/);
  }

  // The original case lies strictly between the old E extremes.
  const original = require('./e5-11045-r0');
  const ctx = context(original.board);
  const snapshot = { st: ctx.facts, facts: [], scope: 'root', version: 2 };
  const oldInfo = Extreme.analyze(ctx, snapshot, ctx.clues[0]);
  assert.equal(oldInfo.minimum, 1);
  assert.equal(oldInfo.maximum, 9);
  assert.equal(ctx.clues[0].value, 7);
  assert.deepEqual([...Extreme.generate(ctx, snapshot)], [],
    '旧 E 极值两条原子都处于非饱和区间，不能单独推出目标');
  const next = Prefix.analyze(ctx, snapshot, ctx.clues[0]);
  assert.deepEqual(next.directions.map(d => d.maxVisible), [1, 3, 3, 1]);
  assert.deepEqual(next.directions.map(d => d.required), [0, 1, 1, 0]);

  const promoted = require('./e-prefix-promoted');
  const promotedCtx = context(promoted.board);
  const promotedInfo = Prefix.analyze(promotedCtx, {
    st: promotedCtx.facts, facts: [], scope: 'root', version: 2,
  }, promotedCtx.clues[0]);
  assert.deepEqual(promotedInfo.directions.map(d => d.maxVisible), [1, 3, 1, 1]);
  assert.deepEqual(promotedInfo.directions.map(d => d.required), [0, 2, 0, 0]);
  assert.equal(promotedInfo.maximum, 7);
  assert.equal(promotedCtx.clues[0].value, 6);
  assert.notEqual(promotedCtx.clues[0].value, promotedInfo.maximum,
    '推广例仍需旧 maxfill 区间以外的前缀推理');
  const promotedOld = Extreme.analyze(promotedCtx, {
    st: promotedCtx.facts, facts: [], scope: 'root', version: 2,
  }, promotedCtx.clues[0]);
  assert.notEqual(promotedOld.minimum, promotedCtx.clues[0].value);
  assert.notEqual(promotedOld.maximum, promotedCtx.clues[0].value);
  assert.deepEqual([...Extreme.generate(promotedCtx, {
    st: promotedCtx.facts, facts: [], scope: 'root', version: 2,
  })], [], '推广例也不能靠旧 E 极值原子得到');
  assert.deepEqual(promotedInfo.claims, [6, 7]);
  assert.equal(Math.abs(Math.floor(promotedCtx.target.cell / 5) - Math.floor(8 / 5)) +
    Math.abs(promotedCtx.target.cell % 5 - 8 % 5), 2, '目标必须不是线索的邻格');
  assert.equal(promotedCtx.facts[18], 1, '推广例用已知雷截断下方视线');

  // Pure checker boundaries: no 8 cap, no empty declaration, consistent
  // impossibility is ignored, and a known-safe prefix does not hide later
  // unknown cells that the same visible prefix still forces.
  for (const emptyBoard of [
    { N: 1, e: true, clues: [{ cell: 0, value: 1 }], st: [0] },
    { N: 3, e: true, clues: [{ cell: 4, value: 5 }],
      st: [0, 0, 0, 0, 0, 0, 0, 0, 0] },
  ]) {
    assert.deepEqual([...Prefix.generate(emptyBoard,
      { st: emptyBoard.st, facts: [], scope: 'root', version: 2 })], []);
  }
  const N = 7, largeSt = new Int8Array(N * N).fill(-1);
  largeSt[0] = 0;
  const large = { N, e: true, clues: [{ cell: 0, value: 13 }] };
  const largeSnap = { st: largeSt, facts: [], scope: 'root', version: 2 };
  const largeSteps = [...Prefix.generate(large, largeSnap)];
  assert.equal(largeSteps.length, 1);
  assert.equal(largeSteps[0].claims.length, 12);
  assert(Prefix.check(large, largeSnap, {
    step: largeSteps[0], claims: largeSteps[0].claims, premises: [],
  }));

  // A prefix of two with its first cell already known safe still fixes the
  // second unknown cell. This is the promoted geometry with its first left
  // cell already open and its flag one step down the clue's lower ray.
  const mixedRows = ['.....', '..?6.', '.....', '...F.', '.....'];
  const mixedFacts = Array.from(Core.parseRows(5, mixedRows));
  const mixed = { N: 5, rows: mixedRows, e: true,
    clues: [{ cell: 8, value: 6 }] };
  const mixedInfo = Prefix.analyze(mixed, {
    st: mixedFacts, facts: [], scope: 'root', version: 2,
  }, mixed.clues[0]);
  assert(mixedInfo);
  assert.equal(mixedInfo.directions[1].required, 2);
  assert(mixedInfo.claims.includes(6));
  assert(!mixedInfo.claims.includes(7));

  // UMD modules stay self-contained. The geometry dependency exposes rays
  // only, so any accidental domain enumeration or clue helper would throw.
  const raysOnly = new Proxy(Eye, {
    get(target, key) {
      assert.equal(key, 'rays', '纯数学模块只能从 geometry core 读取四射线');
      return target[key];
    },
  });
  const sandbox = { HintEyeCore: raysOnly, HintProofView: View };
  sandbox.self = sandbox;
  for (const file of ['proof_eye_prefix.js', 'proof_eye_prefix_view.js']) {
    vm.runInNewContext(fs.readFileSync(path.join(__dirname, '..', file), 'utf8'), sandbox);
  }
  assert.equal(sandbox.HintProofEyePrefix.OP_PREFIX_SAFE, Prefix.OP_PREFIX_SAFE);
  assert.equal(sandbox.HintProofEyePrefixView.handles(Prefix.OP_PREFIX_SAFE), true);
  const umdStep = [...Prefix.generate(ctx, {
    st: ctx.facts, facts: [], scope: 'root', version: 2,
  })][0];
  assert(sandbox.HintProofEyePrefix.check(ctx,
    { st: ctx.facts, facts: [], scope: 'root', version: 2 },
    { step: umdStep, claims: umdStep.claims, premises: [] }));
}

function checkWikiFragment() {
  const file = path.join(__dirname, '..', '..', 'docs', 'e-prefix-wiki-fragment.html');
  const fragment = fs.readFileSync(file, 'utf8');
  assert.match(fragment,
    /^<article id="e-visible-prefix" aria-labelledby="e-visible-prefix-title">/);
  assert.match(fragment, /<figure class="figure">/);
  assert.match(fragment, /<div class="legend-row" aria-hidden="true">/);
  for (const cls of ['lg-safe', 'lg-unk', 'lg-mine'])
    assert(fragment.includes(`class="${cls}"`), 'Wiki 片段应复用实际图例样式：' + cls);

  const titleMatch = fragment.match(/<h2 id="e-visible-prefix-title">([^<]+)<\/h2>/);
  assert(titleMatch, 'Wiki 片段缺少结论标题');
  assert.equal(titleMatch[1], '一条方向上前面的格必须全为空');
  assert.doesNotMatch(titleMatch[1], /[？?]|怎么|如何|计数|扣减/);

  const boardMatch = fragment.match(
    /<div class="mini-board" style="--n:5" role="img" aria-label="[^"]+">([\s\S]*?)<\/div>/);
  assert(boardMatch, 'Wiki 片段缺少五乘五 mini-board');
  assert.match(fragment,
    /<span class="open" style="box-shadow:inset 0 0 0 2px #956018">6<\/span>/,
    '线索 6 应沿用 Wiki 的金框样式');
  const cells = [...boardMatch[1].matchAll(
    /<span class="([^"]+)"(?: style="([^"]*)")?>([^<]*)<\/span>/g)]
    .map(match => ({ cls: match[1], style: match[2] || '', text: match[3] }));
  assert.equal(cells.length, 25, '推广盘必须完整画出 25 格');
  assert.deepEqual(cells.map(cell => cell.text), [
    '?', '?', '?', '?', '?',
    '?', 'A', '?', '6', '?',
    '2', '?', '?', '?', '?',
    '?', '?', '?', '旗', '?',
    '?', '?', '?', '?', '4',
  ]);
  assert.deepEqual(cells.map(cell => cell.cls), [
    'unknown', 'unknown', 'unknown', 'unknown', 'unknown',
    'unknown', 'unknown', 'unknown', 'open', 'unknown',
    'open', 'unknown', 'unknown', 'unknown', 'unknown',
    'unknown', 'unknown', 'unknown', 'flag', 'unknown',
    'unknown', 'unknown', 'unknown', 'unknown', 'open',
  ]);
  const clue = cells.findIndex(cell => cell.text === '6');
  const target = cells.findIndex(cell => cell.text === 'A');
  const flag = cells.findIndex(cell => cell.text === '旗');
  assert.equal(clue, 8);
  assert.equal(flag, 18);
  assert.equal(target, 6);
  for (const index of [6, 7]) {
    assert.match(cells[index].style, /background:#f4e4be/,
      '目标 A 与左侧紧邻待推出格应有单独高亮底色');
    assert.match(cells[index].style, /box-shadow:inset 0 0 0 2px #956018/,
      '目标 A 与左侧紧邻待推出格应有单独高亮框');
  }
  assert.equal(cells[5].style, '', '普通未定格应保留标准蓝底');
  assert.equal(Math.abs(Math.floor(target / 5) - Math.floor(clue / 5)) +
    Math.abs(target % 5 - clue % 5), 2, '目标 A 应距线索两格');
  assert.equal(Math.floor(flag / 5) - Math.floor(clue / 5), 2,
    '已知雷应在下方射线第二个位置截断视线');

  const visible = fragment.replace(/<[^>]*>/g, ' ').replace(/\s+/g, ' ');
  assert.doesNotMatch(visible,
    /前缀|射线|视线|名额|容量|份雷计数|undefined|NaN/);
  const ruleAt = visible.indexOf('[E] 数字格自己算 1 格');
  const questionAt = visible.indexOf('A 是不是空？');
  assert(ruleAt >= 0 && questionAt > ruleAt, '应先讲 E 规则，再明确问目标 A 是不是空');
  assert(visible.includes('三个方向连同数字自己，合起来最多只能看见 4 格'));
  assert(visible.includes(
    '线索 6 的读数是 6，但刚才数出的那些位置合起来最多只能看见 4 格，'));
  assert(visible.includes('所以左边至少还要看见 2 格。'));
  assert(!visible.includes('还要看见 5 格'), '不再重复做减法');
  assert(!visible.includes('另外三个方向最多只给出 3 格'), '不再重复数另外三方向');
  assert(visible.includes('这条方向从紧邻数字开始的前若干格必须全为空'));
  assert(visible.includes('标着 A 的目标格是空'));
}

function main(args) {
  checkReplacementAndCore();
  checkWikiFragment();
  const selected = args.length ? args : names;
  const results = [];
  for (const name of selected) {
    assert(names.includes(name), '未知 e-prefix 样例：' + name);
    const result = checkPattern(require('./' + name));
    results.push({ name, ...result });
    console.log(`PASS ${name} · ${result.ops.join(' → ')} · ${result.title}`);
  }
  if (!args.length) {
    console.log('PASS E 前缀原子替代 maxfill · 原例与推广均非旧极值 · 撤销前提拒绝且存在相反模型');
    console.log('PASS 旧 maxfill 两例图卡 · 蓝区、方向视线、必见前缀与 Wiki 链接均可读');
    console.log('PASS Wiki 片段 · 线索 6、旗 18、目标 A 距线索两格 · 正文可直接核对');
    console.log('PASS Cases.generateProof / 公共 replayNode / proofWriter 图卡 / UMD 边界');
  }
  return results;
}

module.exports = {
  registry,
  runtime,
  services,
  SEARCH,
  context,
  find,
  search,
  checkPattern,
  checkReplacementAndCore,
  checkWikiFragment,
  run: main,
};

if (require.main === module) main(process.argv.slice(2));
