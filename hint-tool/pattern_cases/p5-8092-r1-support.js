'use strict';

const assert = require('node:assert/strict');
const crypto = require('node:crypto');
const fs = require('node:fs');
const vm = require('node:vm');

const Wall2 = require('../wall2_core');
const Core = require('../proof_core');
const State = require('../proof_state');
const Composition = require('../proof_composition');
const Certificate = require('../proof_certificate');
const Simple = require('../proof_wall2_simple');
const Saturation = require('../proof_p_arc_saturation');
const Cards = require('../proof_p_arc_saturation_view');
const View = require('../proof_view');
const Prover = require('../prover');
const Audit = require('../scan_proof_audit');

const ORIGINAL_INPUT = Object.freeze({
  N: 5,
  rows: Object.freeze(['...11', '1.2..', '.2.2.', '....3', '1....']),
  target: Object.freeze({ cell: 14, value: 1 }),
  evidence: Object.freeze([Object.freeze({ kind: 'clue', cell: 19, value: 3, p: true })]),
  p: true,
});
const SOURCE_JSONL = '/home/cgf/文档/GitHub/14msv-proof-scan-data/supplemental-5439f06/P-5/hints.jsonl';
const EVIDENCE_SHA = '1a4e0549282281eb194c21672720e3e2e32d2dc56f6ce353c105ee33edb80691';

// Sidecar registration is used only by explicitly independent checker/negative
// assertions below. Positive discovery and verification always use Prover.
const base = Composition.createRegistry();
const negativeRegistry = Object.freeze({
  ...base,
  operators: Object.freeze({ ...base.operators, ...Saturation.operators }),
});
const negativeRuntime = Certificate.createRuntime(negativeRegistry);
const plain = value => String(value).replace(/<[^>]*>/g, '');
const same = (a, b) => JSON.stringify(a) === JSON.stringify(b);

function context(board) {
  const N = board.rows.length;
  assert(Core.validRows(N, board.rows), '盘面 rows 无效');
  assert(Core.validTarget(board.target, N * N), '目标格无效');
  const facts = Array.from(Core.parseRows(N, board.rows));
  assert.equal(facts[board.target.cell], -1, '目标必须仍未翻开');
  return {
    N, n: N * N,
    rows: board.rows.slice(),
    p: board.p === true,
    clues: structuredClone(board.clues),
    facts,
    adj: Core.buildAdj(N),
    target: { ...board.target },
    version: 2,
  };
}

function publicInput(ctx, target) {
  assert.equal(ctx.p, true, '公开验收输入必须启用 [P]');
  return {
    N: ctx.N,
    rows: ctx.rows.slice(),
    target: { ...target },
    evidence: ctx.clues.map(clue => ({
      kind: 'clue', cell: clue.cell, value: clue.value, p: true,
    })),
    p: true,
  };
}

function publicProof(ctx, target) {
  const input = publicInput(ctx, target);
  const result = Prover.proveHint(input);
  assert.equal(result.ok, true, result.error || '默认 Prover.proveHint 未找到证明');
  assert.equal(result.proof?.mode, 'direct', '默认入口应返回直接证明');
  const checked = Prover.verifyProof(result.proof);
  assert.equal(checked.ok, true, (checked.errors || []).join('；'));
  assert.equal(checked.trace?.status, 'proved');
  assert.equal(checked.trace.assumptions.length, 0);
  assert(checked.trace.steps.every(entry => entry.children.length === 0));
  return { input, result, checked };
}

function find(ctx, initial, target) {
  assert(same(Array.from(initial), ctx.facts), '正例 finder 必须从盘面初始事实出发');
  const { result, checked } = publicProof(ctx, target);
  const rendered = Cards.render(result.proof, checked.trace);
  assert.equal(rendered.cards.length, 2);
  const second = rendered.cards[1];
  checkConclusionContent(second);
  assert(Prover.renderProofHtml(result.proof).includes(second.text),
    '公共 HTML 第二卡正文必须来自同一图卡');
  assert(Prover.renderProofText(result.proof).includes(plain(second.text.replace(/<br>/g, ' '))),
    '公共纯文本第二卡正文必须来自同一图卡');
  return result.proof.root;
}

function checkConclusionContent(card) {
  const text = plain(card.text);
  assert(text.startsWith('前一步已说明每段都形成最多的雷组。'),
    '第二卡必须直接承接第一卡的数量结论');
  assert(!/\[P\]|读数是|环上没有已知雷|把未定格隔成|逐段看|共 \d+ 格|最多形成|各段最多组数的合计/.test(text),
    '第二卡不能重复规则、切段、逐段格数和最大组数的介绍');
  assert.match(text, /奇数长度段达到最多组数时，每组雷各占一格、相邻两组之间各留一个空格，就正好排满整段/);
  assert.match(text, /两端不能再留空，组内不能多放雷，组间不能多留空格/);
  assert.match(text, /只能从雷开始，按雷、空、雷……交替，并以雷结束/);
  assert(text.includes(`所以${plain(card.title)}。`), '第二卡必须明确写出目标格结论');
  assert.match(card.text, /href="proof-wiki\.html#p-arc-max-saturation"/);
}

function verifyFrozenOriginal() {
  if (!fs.existsSync(SOURCE_JSONL)) return false;
  const line = fs.readFileSync(SOURCE_JSONL, 'utf8').split('\n')[1];
  const record = JSON.parse(line);
  assert.equal(record.id, 'normal:P:5x5/[P]5x5-10-8092@r1');
  const sha = crypto.createHash('sha256').update(JSON.stringify(record.evidence)).digest('hex');
  assert.equal(sha, EVIDENCE_SHA, '冻结 evidence 哈希不符');
  assert.deepEqual({
    N: record.N,
    rows: record.rows,
    target: record.target,
    evidence: record.evidence,
    p: record.ruleOptions.p,
  }, JSON.parse(JSON.stringify(ORIGINAL_INPUT)));
  assert.deepEqual(record.proverInput, JSON.parse(JSON.stringify(ORIGINAL_INPUT)),
    '冻结行的 proverInput 与原调用输入不一致');
  return true;
}

function checkRendered(ctx, checked, atom) {
  const result = Cards.render(ctx, checked.trace);
  assert.equal(result.cards.length, 2, 'P 饱和推理应恰好呈现两张卡');
  const built1 = result.items[0], built2 = result.items[1];
  const card1 = built1.card, card2 = built2.card;
  const info = built1.analysis;
  const title1 = plain(card1.title), title2 = plain(card2.title);
  assert.equal(title1, '每段都形成最多的雷组');
  assert.match(title2, /^[A-Z](?:是雷|为空)$/, '第二张标题必须只写具体格结论');
  assert(!/范式|方法|计数|？|\?|坐标|名额|容量/.test(title1 + title2));
  assert.match(result.text, /^第 1 步：每段都形成最多的雷组/);
  assert.match(result.text, /\n第 2 步：/);
  assert.match(result.text, /\[P\]/);
  assert.match(result.text, /最多形成/);
  assert.match(result.text, /逐段看/);
  assert.match(result.text, /已知空格或盘外空位/);
  assert.match(result.text, /各段最多组数的合计正好等于/);
  assert.match(result.text, /每一段都必须达到自己的最多雷组数/);
  assert.match(result.text, /奇数长度段达到最多组数/);
  assert.match(result.text, /雷、空、雷/);
  assert(!/名额|容量|份雷计数|反证|假设|分类|枚举|逐项|全部布局|联立|undefined|NaN/.test(result.text));
  assert(!/第\s*\d+\s*行|第\s*\d+\s*列/.test(result.text), '图卡正文不能回退到坐标');

  const text1 = plain(card1.text), text2 = plain(card2.text);
  assert(!/奇数长度段|雷、空、雷|这一关系的通用说明/.test(text1),
    '第一张卡只说明每段达到最多雷组，不能提前写交替结论');
  assert(!/是雷|为空/.test(title1 + text1),
    '第一张卡不能提前标出任何最终雷空');
  assert.deepEqual(card1.after, atom.before, '第一张卡不能改变盘面格值');
  assert.equal(card1.opts.newCells.size, 0, '第一张卡不能有推得出的雷空格');
  checkConclusionContent(card2);

  assert(card2.opts.letters.has(ctx.target.cell), '目标必须有单格字母');
  assert(info.conclusions.every(item => card2.opts.letters.has(item.cell)),
    '每个已推出格都必须有单格字母');
  for (const item of info.conclusions) {
    const letter = card2.opts.letters.get(item.cell);
    assert(text2.includes(`${letter}${item.val ? '是雷' : '为空'}`),
      '第二张卡必须逐格写出实际推出的雷空');
  }

  for (const card of [card1, card2]) {
    assert(card.opts.clueBadges.has(atom.step.args.clue.cell), '两张卡都必须标出授权线索');
    for (const arc of info.arcs) {
      assert(arc.cells.every(cell => card.opts.letters.has(cell)),
        '两张卡都要为每段未知格按环序标出单格字母');
      if (arc.length > 1)
        assert(arc.cells.every(cell => card.opts.regionColors.has(cell)),
          '两张卡中的多格段都必须完整染色');
    }
    assert(card.figureCaption.startsWith('<div class="p-arc-cut-caption" ' +
      'style="max-width:240px;margin-top:6px;font-size:12px;line-height:1.5">'),
      '图注必须是限制宽度的块级 div，才能排在棋盘下方');
    assert(card.figureCaption.endsWith('</div>'));
    assert(result.html.includes(card.figureCaption), '块级图注必须原样进入 HTML');
    const caption = plain(card.figureCaption);
    assert(!/[<>]/.test(caption), '图注纯文本不能残留标签');
    if (info.ring.some(cell => cell < 0)) assert.match(caption, /盘外空位在/);
    if (info.ring.some(cell => cell >= 0 && info.before[cell] === 0))
      assert.match(caption, /已知空切口在/);
    assert(result.text.includes(`图下：${caption}`),
      '公共纯文本图注必须与同一块级图注剥离后的文字一致');
    assert.equal(card.role, 'derive');
    assert.equal(card.scope, 'root');
  }
  assert.equal(card2.after[ctx.target.cell], ctx.target.value, '推后盘面目标值不符');
  assert.equal((result.html.match(/p-arc-max-saturation-card/g) || []).length, 2);
  assert.equal((result.html.match(/class="pfig"/g) || []).length, 2);
  assert.match(result.html, /pbadge/);
  assert.match(result.html, /target/);
  assert.match(result.html, /wr-/);
  assert(!/undefined|NaN/.test(result.html));

  const corrupted = structuredClone(checked.trace);
  corrupted.steps[0].after[ctx.target.cell] = 1 - ctx.target.value;
  assert.throws(() => Cards.render(ctx, corrupted), /步骤后的盘面与声明不符/);
  const missingRead = structuredClone(checked.trace);
  missingRead.steps[0].reads.pop();
  assert.throws(() => Cards.render(ctx, missingRead), /读取记录/);
  const badEnd = structuredClone(checked.trace);
  badEnd.after[ctx.target.cell] = 1 - ctx.target.value;
  assert.throws(() => Cards.render(ctx, badEnd), /trace 终点/);
  const badChildren = structuredClone(checked.trace);
  badChildren.children = [{ trace: {} }];
  assert.throws(() => Cards.render(ctx, badChildren), /根 trace 含未解释的子证明/);
  const badAssumed = structuredClone(checked.trace);
  badAssumed.assumed[ctx.target.cell] = ctx.target.value;
  assert.throws(() => Cards.render(ctx, badAssumed), /假定后的盘面/);
  assert.throws(() => Cards.render({ ...ctx, p: false }, checked.trace), /授权 P 线索/);
  assert.throws(() => Cards.render(ctx, atom), /完整 trace/,
    '公共 render 不能只接收一条看似合法的算子步骤');
  const hidden = structuredClone(checked.trace);
  const unexplained = structuredClone(atom);
  unexplained.index = hidden.steps.length;
  unexplained.step = { ...unexplained.step, op: 'count.fill' };
  hidden.steps.push(unexplained);
  hidden.after = unexplained.after;
  assert.throws(() => Cards.render(ctx, hidden), /没有对应的逐格解释：count\.fill/,
    '完整 trace 中不能靠当前算子名跳过其他步骤');
  assert.throws(() => Cards.render({ ...ctx, root: { scope: 'root', steps: [] } }, checked.trace),
    /trace 与证明根节点/, '公开证明根节点不能与所渲染 trace 脱节');
  return { title: title2, titles: [title1, title2], text: result.text, html: result.html,
    cards: result.cards };
}

function checkFixture(fixture, label) {
  const ctx = context(fixture.board);
  const { checked } = publicProof(ctx, ctx.target);
  assert.equal(checked.trace.steps.length, fixture.maxSteps,
    '默认入口的实际步骤数应等于样例承诺');
  const atom = checked.trace.steps[0];
  assert.equal(atom.step.op, fixture.op);
  assert.equal(atom.step.premises.length, 0);
  assert.equal(atom.step.children.length, 0);
  assert.equal(atom.before[ctx.target.cell], -1);
  assert.equal(atom.after[ctx.target.cell], ctx.target.value);
  assert.deepEqual(atom.step.claims.map(claim => claim.prop.body), fixture.expected);
  assert.equal(atom.step.args.clue.cell, ctx.clues[0].cell);
  assert.equal(atom.step.args.clue.value, ctx.clues[0].value);

  const snapshot = State.snapshot(State.createState(ctx, ctx.facts));
  const info = Saturation.analyze(ctx, snapshot, atom.step.args.clue);
  assert(info?.saturated, '饱和前提应成立');
  assert.equal(info.totalMax, fixture.totalMax);
  assert.deepEqual(info.arcs.map(arc => arc.cells), fixture.arcs);
  assert.deepEqual(info.claims, fixture.expected);
  assert.deepEqual(atom.reads.map(entry => entry.cell),
    [...new Set([ctx.clues[0].cell, ...Wall2.ring(ctx.N, ctx.clues[0].cell).filter(cell => cell >= 0)])]
      .sort((a, b) => a - b));

  const noTotal = new Proxy(ctx, {
    get(object, key) {
      assert.notEqual(key, 'total', 'P 饱和算子不得读取总雷数');
      assert.notEqual(key, 'adj', 'P 饱和算子必须重算环，不能信任 supplied adjacency');
      return object[key];
    },
  });
  assert(Saturation.check(noTotal, snapshot, {
    step: atom.step, claims: atom.step.claims, premises: [],
  }));
  assert([...Saturation.generate(noTotal, snapshot)].some(step => step.op === fixture.op));

  const rendered = checkRendered(ctx, checked, atom);
  console.log(`PASS ${label} · ${fixture.arcs.length} 段 / 上限 ${fixture.totalMax} · ` +
    `2 卡：${rendered.titles.join(' → ')}`);
}

function checkRejections() {
  const fixture = require('./p5-8092-r1');
  assert.equal(fixture.maxSteps, 1, '原例单命令应承诺一步完成');
  assert.equal(fixture.reject?.op, Saturation.OP, '原例必须携带 check_pattern 同命令拒绝条件');
  const ctx = context(fixture.board);
  const { checked } = publicProof(ctx, ctx.target);
  const atom = checked.trace.steps[0];
  const state = State.createState(ctx, ctx.facts);
  // Independent negative checks deliberately use the sidecar inspector.
  // Positive fixture discovery above and below stays on Prover.
  const inspect = (c, st, step) => negativeRuntime.inspectOperator(c,
    State.createState(c, st), step);

  assert.equal(Saturation.analyze({ ...ctx, p: false }, State.snapshot(state), ctx.clues[0]), null);
  assert.equal(Saturation.analyze({ ...ctx, clues: [] }, State.snapshot(state), ctx.clues[0]), null);
  assert.equal(Saturation.analyze({ ...ctx, clues: [ctx.clues[0], { ...ctx.clues[0] }] },
    State.snapshot(state), ctx.clues[0]), null);
  assert.equal(Saturation.analyze({ ...ctx, clues: [{ ...ctx.clues[0], value: 2 }] },
    State.snapshot(state), ctx.clues[0]), null);

  const wrongRows = ctx.rows.slice();
  wrongRows[3] = '....2';
  assert.equal(Saturation.analyze({ ...ctx, rows: wrongRows }, State.snapshot(state), ctx.clues[0]), null);

  const unsafeClue = ctx.facts.slice();
  unsafeClue[19] = -1;
  assert.equal(Saturation.analyze(ctx,
    State.snapshot(State.createState(ctx, unsafeClue, { version: 2 })), ctx.clues[0]), null);

  const knownMine = ctx.facts.slice();
  knownMine[14] = 1;
  assert.equal(Saturation.analyze(ctx,
    State.snapshot(State.createState(ctx, knownMine, { version: 2 })), ctx.clues[0]), null);

  // Use the same fixture rejection mutation as check_pattern.js. Authorization
  // stays at clue 19 = 3 while the remaining arcs top out at 2 runs.
  const weakenedBoard = structuredClone(fixture.board);
  fixture.reject.change(weakenedBoard);
  assert.notDeepEqual(weakenedBoard, fixture.board, '同命令反例必须改变关键前提');
  const weakened = context(weakenedBoard);
  const weakenedInfo = Saturation.analyze(weakened,
    State.snapshot(State.createState(weakened, weakened.facts)), weakened.clues[0]);
  assert(weakenedInfo && !weakenedInfo.saturated && weakenedInfo.claims.length === 0,
    '撤去三格未知段尾格后，剩余各段最多只有 2 组雷');
  assert.equal(inspect(weakened, weakened.facts, atom.step), null,
    '撤去三格未知段尾格后，原读数不能继续填充');

  for (const bad of [
    (() => { const x = structuredClone(atom.step); x.claims[0].prop.body.val = 0; return x; })(),
    (() => {
      const x = structuredClone(atom.step);
      x.claims = [{ ...structuredClone(x.claims[0]), id: 1,
        prop: { theory: 'bool', body: { cell: 0, val: 1 } } }];
      return x;
    })(),
    (() => {
      const x = structuredClone(atom.step);
      x.claims.push({ ...structuredClone(x.claims[0]), id: x.claims.at(-1).id + 1 });
      return x;
    })(),
    (() => { const x = structuredClone(atom.step); x.premises = [{ kind: 'clue', cell: 19 }]; return x; })(),
  ]) assert.equal(inspect(ctx, ctx.facts, bad), null);

  // Even saturated arcs have a maximum count but no individually forced cell.
  const evenBoard = {
    rows: ['..?', '?2.', '???'], p: true,
    clues: [{ cell: 4, value: 2 }], target: { cell: 5, value: 1 },
  };
  const even = context(evenBoard);
  const evenInfo = Saturation.analyze(even,
    State.snapshot(State.createState(even, even.facts)), even.clues[0]);
  assert.deepEqual(evenInfo.arcs.map(arc => arc.cells), [[0, 1], [5]]);
  assert.deepEqual(evenInfo.claims, [{ cell: 5, val: 1 }],
    '偶数长度饱和段虽达到上界，也不得逐格下定论');
  for (const val of [0, 1]) {
    const step = {
      kind: 'operator', op: Saturation.OP, args: { clue: even.clues[0] }, premises: [],
      claims: [{ id: 1, prop: { theory: 'bool', body: { cell: 0, val } } }], children: [],
    };
    assert.equal(Saturation.check(even, State.snapshot(State.createState(even, even.facts)), {
      step, claims: step.claims, premises: [],
    }), false, '偶数长度段中的单格不能由最大组数推出');
  }
  const evenChecked = publicProof(even, even.target).checked;
  const evenAtom = evenChecked.trace.steps[0];
  const evenRendered = checkRendered(even, evenChecked, evenAtom);
  assert.match(evenRendered.title, /^[A-Z]是雷$/);
}

function checkBoundaries() {
  // A clockwise open arc may cross slot 7 -> 0.
  const crossing = context({
    rows: ['..?', '.3?', '??.'], p: true,
    clues: [{ cell: 4, value: 3 }], target: { cell: 0, value: 0 },
  });
  const crossingSnapshot = State.snapshot(State.createState(crossing, crossing.facts));
  const info = Saturation.analyze(crossing, crossingSnapshot, crossing.clues[0]);
  assert.deepEqual(info.arcs.map(arc => arc.cells), [[8], [3, 0, 1]]);
  assert.deepEqual(info.claims, [
    { cell: 0, val: 0 }, { cell: 1, val: 1 }, { cell: 3, val: 1 }, { cell: 8, val: 1 },
  ]);
  const crossingChecked = publicProof(crossing, crossing.target).checked;
  checkRendered(crossing, crossingChecked, crossingChecked.trace.steps[0]);

  // The prior one-arc atom cannot handle the original's two separate arcs.
  const original = context(require('./p5-8092-r1').board);
  const originalSnapshot = State.snapshot(State.createState(original, original.facts));
  const old = Simple.analyze(original, originalSnapshot, original.clues[0]);
  assert.equal(old.zeroClaims.length, 0);
  assert.equal(old.oddClaims.length, 0);
  assert.equal(old.arc.length, 0);

  // Production dedup: one odd open arc stays on the old recipe, while the
  // new checker remains general and accepts one- or multi-arc saturation.
  const single = context({
    rows: ['...', '?2?', '???'], p: true,
    clues: [{ cell: 4, value: 2 }], target: { cell: 1, value: 0 },
  });
  const singleSnapshot = State.snapshot(State.createState(single, single.facts));
  const singleInfo = Saturation.analyze(single, singleSnapshot, single.clues[0]);
  assert.deepEqual(singleInfo.arcs.map(arc => arc.cells), [[0, 1, 2]]);
  assert.equal([...Saturation.generate(single, singleSnapshot)].length, 0,
    '生产 generate 应把单开弧留给既有 odd-arc-fill');
  const singleStep = {
    kind: 'operator', op: Saturation.OP, args: { clue: single.clues[0] },
    premises: [], children: [],
    claims: singleInfo.claims.map((body, index) => ({
      id: index + 1, prop: { theory: 'bool', body },
    })),
  };
  assert(Saturation.check(single, singleSnapshot, {
    step: singleStep, claims: singleStep.claims, premises: [],
  }), '新 checker 仍应接受一段饱和');
  const singleChecked = publicProof(single, single.target).checked;
  assert.equal(singleChecked.trace.steps[0].step.op, 'bool.wall2-odd-arc-fill',
    '单开弧的默认生产入口应继续使用既有算子');

  // UMD module uses only ring geometry, never domain enumeration.
  const browser = { self: { HintWall2Core: { ring: Wall2.ring } } };
  vm.runInNewContext(fs.readFileSync(require.resolve('../proof_p_arc_saturation'), 'utf8'), browser);
  assert.equal(typeof browser.self.HintProofPArcSaturation.check, 'function');
  const originalChecked = publicProof(original, original.target).checked;
  const atom0 = originalChecked.trace.steps[0];
  assert(browser.self.HintProofPArcSaturation.check(original, originalSnapshot, {
    step: atom0.step, claims: atom0.step.claims, premises: [],
  }));
  browser.self.HintProofCore = Core;
  browser.self.HintProofView = View;
  vm.runInNewContext(fs.readFileSync(require.resolve('../proof_p_arc_saturation_view'), 'utf8'), browser);
  const browserRendered = browser.self.HintProofPArcSaturationView.render(original, originalChecked.trace);
  assert.equal(browserRendered.cards.length, 2);
  for (const card of browserRendered.cards)
    assert.match(card.figureCaption, /^<div class="p-arc-cut-caption" /);
  assert.match(browserRendered.text, /第 1 步：每段都形成最多的雷组/);
  assert.match(browserRendered.text,
    /奇数长度段达到最多组数/);
  assert.match(plain(browserRendered.cards[0].figureCaption), /盘外空位在右上、正右、右下/);
  assert.match(plain(browserRendered.cards[1].figureCaption), /盘外空位在右上、正右、右下/);
}

function reportDefaultEntry() {
  assert.equal(typeof Composition.registry.operators[Saturation.OP]?.generate, 'function',
    '默认生产注册表缺少 P 饱和算子，公共验收不能退回 sidecar');
  const promotedCtx = context(require('./p5-8092-r1-promoted').board);
  const cases = [
    { label: '原盘', input: ORIGINAL_INPUT, title: 'A是雷',
      cuts: [/盘外空位在右上、正右、右下/, /已知空切口在左上/] },
    { label: '推广', input: publicInput(promotedCtx, promotedCtx.target), title: 'A为空',
      cuts: [/已知空切口在正上、正下、正左/] },
  ];
  for (const item of cases) {
    const input = JSON.parse(JSON.stringify(item.input));
    const result = Prover.proveHint(input);
    assert(result.ok, `${item.label}默认生产入口应找到证明`);
    assert.equal(result.proof.mode, 'direct');
    assert.equal(result.proof.root.steps.length, 1);
    const checked = Prover.verifyProof(result.proof);
    assert(checked.ok, checked.errors.join('；'));
    assert.equal(checked.trace.steps[0].step.op, Saturation.OP);
    const publicText = Prover.renderProofText(result.proof);
    const publicHtml = Prover.renderProofHtml(result.proof);
    assert.match(publicText, /\[P\]/);
    assert.match(publicText, /最多形成/);
    assert.match(publicText, /已知空格或盘外空位/);
    const firstStep = publicText.indexOf('第 1 步：每段都形成最多的雷组');
    const secondStep = publicText.indexOf('第 2 步：');
    assert(firstStep >= 0 && secondStep > firstStep, '公共正文应按顺序呈现两张 P 图卡');
    assert(!/是雷|为空/.test(publicText.slice(firstStep, secondStep)),
      '公共第一卡不能提前写出最终雷空');
    const secondBody = publicText.slice(secondStep).split(' 图下：')[0];
    assert.match(secondBody, /前一步已说明每段都形成最多的雷组/);
    assert(!/\[P\]|读数是|逐段看|最多形成|各段最多组数的合计/.test(secondBody),
      '公共第二卡不能再复制第一卡的规则和逐段上限');
    assert.match(publicText, /奇数长度段达到最多组数/);
    assert(publicText.includes(`所以${item.title}。`), '公共第二卡必须写出目标结论');
    for (const pattern of item.cuts) assert.match(publicText, pattern);
    assert(!/枚举|逐项尝试|名额|容量|undefined|NaN/.test(plain(publicText)));
    assert.equal((publicHtml.match(/p-arc-max-saturation-card/g) || []).length, 2);
    assert.match(publicHtml, /data-proof-title="每段都形成最多的雷组"/);
    assert(publicHtml.includes(`data-proof-title="${item.title}"`));
    assert.match(publicHtml, /pbadge/);
    assert.match(publicHtml, /target/);
    assert.match(publicHtml, /wr-/);
    assert.equal((publicHtml.match(/class="p-arc-cut-caption"/g) || []).length, 2);
    assert.match(publicHtml, /max-width:240px;margin-top:6px;font-size:12px;line-height:1\.5/);
    assert(!publicText.includes('<div'), '公共纯文本不能残留块级图注标签');
    const audit = Audit.auditProof(JSON.parse(JSON.stringify(item.input)), result);
    assert.equal(audit.verified, true, audit.reason);
    assert.equal(audit.classification, 'verified-simple-candidate', audit.reason);
    assert(audit.flags.includes('checked-readable-relation:' + Saturation.OP),
      '公共审计必须通过已解释的 P 图卡认可该关系，不能仅凭算子名放行');
    assert(!audit.flags.includes('text-enumeration'));
    assert(!audit.flags.some(flag =>
      /hidden-enumeration|proof-text-render-failed|evidence-boundary-failed/.test(flag)));
    assert.equal(audit.cardMetric?.available, true, audit.reason);
    assert.equal(audit.renderedCardCount, 2);
    assert.deepEqual(audit.cardMetric.cards.map(card => card.title),
      ['每段都形成最多的雷组', item.title]);
    assert.deepEqual(audit.cardMetric.repeatedConclusionCandidates, []);
  }
  console.log('DEFAULT ENTRY 已接入：原推广 P.proveHint、公共 verify/render 与 audit 均通过，各 2 卡。');
}

function main() {
  const frozen = verifyFrozenOriginal();
  checkFixture(require('./p5-8092-r1'), '原盘 p5-8092-r1');
  checkFixture(require('./p5-8092-r1-promoted'), '推广 p5-8092-r1-promoted');
  checkRejections();
  checkBoundaries();
  reportDefaultEntry();
  console.log('PASS P 多开弧最大值饱和、原例、三弧推广、拒绝测试、图卡与 UMD' +
    (frozen ? '；冻结第 2 行已精确核对' : '；未找到冻结文件，跳过外部核对'));
}

module.exports = {
  ORIGINAL_INPUT, context, publicInput, publicProof, find,
  checkFixture, checkRejections, checkBoundaries,
};
if (require.main === module) main();
