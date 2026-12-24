'use strict';

/*
 * Acceptance and strict-rejection support for the two [N] zero-pair fixtures.
 *
 * Every positive run below calls the production Prover.proveHint(input) with
 * no options, verifies the returned proof with the public Certificate, and
 * renders through the public Render/View and audit entries.  The tests also
 * exercise real multi-cell groups and real balanced/unbalanced flags; no
 * proof or trace fragment is hand-filled into a positive case.
 */

const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const Core = require('../proof_core');
const Engine = require('../engine');
const Prover = require('../prover');
const Certificate = require('../proof_certificate');
const View = require('../proof_n_zero_pairs_view');
const Audit = require('../scan_proof_audit');

const stable = value => {
  const normalize = item => {
    if (item === null || typeof item !== 'object') return item;
    if (ArrayBuffer.isView(item)) return Array.from(item);
    if (Array.isArray(item)) return item.map(normalize);
    const out = {};
    for (const key of Object.keys(item).sort())
      if (item[key] !== undefined) out[key] = normalize(item[key]);
    return out;
  };
  return JSON.stringify(normalize(value));
};
const clone = value => JSON.parse(JSON.stringify(value));
const stripHtml = value => String(value).replace(/<[^>]*>/g, '');
const sameCells = (a, b) => Array.isArray(a) && Array.isArray(b) &&
  a.length === b.length && a.every((cell, index) => cell === b[index]);
const sorted = cells => [...new Set(cells)].sort((a, b) => a - b);

function inputFor(ctx, target = ctx.target) {
  assert(Array.isArray(ctx.rows) && Core.validRows(ctx.N, ctx.rows, false),
    'fixture 盘面无效');
  const evidence = ctx.evidence
    ? clone(ctx.evidence)
    : (ctx.clues || []).map(clue => ({
      kind: 'clue', cell: clue.cell, value: clue.value,
      cancellation: true, coloring: 'checker',
    }));
  return {
    N: ctx.N,
    rows: ctx.rows.slice(),
    target: { ...target },
    evidence,
    cancellation: true,
    coloring: 'checker',
  };
}

function runDefault(ctx, expected = {}) {
  const input = inputFor(ctx);
  const result = Prover.proveHint(input);
  assert.equal(result.ok, true, '默认无 options 入口没有证明：' + (result.error || ''));
  const proof = result.proof;
  assert(proof, '默认入口必须返回完整 proof');
  if (expected.version !== undefined) assert.equal(proof.version, expected.version);
  assert.equal(proof.mode, 'direct');
  assert.equal(proof.total, null, 'fixture 没有总雷数证据');
  assert.equal(proof.cancellation, true);
  assert.equal(proof.coloring || 'checker', 'checker');
  if (expected.ops) {
    const actual = proof.root.steps.map(step => step.op || step.rule?.type);
    assert.deepEqual(actual, expected.ops, '默认入口的步骤链不符');
  }
  if (expected.steps !== undefined)
    assert.equal(proof.root.steps.length, expected.steps, '默认入口步数不符');
  const checked = Certificate.verifyProof(clone(proof));
  assert.equal(checked.ok, true, '公共回放失败：' + (checked.errors || []).join('；'));
  assert.equal(checked.trace.status, 'proved');
  assert.equal(checked.trace.steps.length, proof.root.steps.length);
  return { input, result, proof, checked, trace: checked.trace };
}

function find(ctx, initial, target, expected = {}) {
  assert.deepEqual(Array.from(initial), Array.from(ctx.facts),
    'check_pattern 的初始状态与盘面不符');
  return runDefault({ ...ctx, target }, expected).proof.root;
}

function groupFor(card, cells) {
  const wanted = sorted(cells);
  const group = card.groups.find(item => sameCells(item.cells, wanted));
  assert(group, '图卡缺少格组：' + wanted.join(','));
  return group;
}

function assertCardGroups(card, proof) {
  assert(Array.isArray(card.groups) && card.groups.length,
    '每张卡必须记录参与推理的浅深组');
  const expectedCells = new Set(card.groups.flatMap(group => group.cells));
  const letters = new Map(), colors = new Map();
  for (const group of card.groups) {
    const wantedColor = group.parity === 'light' ? 'blue' : 'orange';
    assert.equal(group.color, wantedColor, '浅色必须是蓝底，深色必须是橙底');
    for (const cell of group.cells) {
      const boardParity = Engine.cancellationSign(proof.N, cell, 'checker') > 0
        ? 'light' : 'dark';
      assert.equal(group.parity, boardParity,
        '图卡浅深归属必须与该格棋盘颜色一致');
      assert.equal(card.opts.letters.get(cell), group.label,
        '参与推理的格必须保留同字母标记');
      assert.equal(card.opts.regionColors.get(cell), wantedColor,
        '参与推理的格必须保留浅深底色');
      letters.set(cell, group.label);
      colors.set(cell, wantedColor);
    }
  }
  assert.equal(card.opts.letters.size, expectedCells.size,
    '不得给未参与本卡推理的格加字母');
  assert.equal(card.opts.regionColors.size, expectedCells.size,
    '不得给未参与本卡推理的格染色');
  assert.deepEqual(sorted([...card.opts.letters.keys()]), sorted([...expectedCells]));
  assert.deepEqual(sorted([...card.opts.regionColors.keys()]), sorted([...expectedCells]));
  return { letters, colors };
}

function checkView(proof, trace, expected) {
  const rendered = View.render(proof, trace);
  const source = rendered.cards.filter(card => card.role === 'source-pairs');
  const finalCard = rendered.cards.at(-1);
  assert(finalCard && finalCard.role === 'zero-fill');
  assert.equal(rendered.cards.length, source.length + 1);
  assert.equal(source.length, Math.ceil(expected.pairs / 3), '来源对子卡数量不符');
  assert.equal(source.reduce((sum, card) => sum + card.pairCount, 0), expected.pairs);

  for (const card of source) {
    if (expected.pairs > 1)
      assert(card.pairCount >= 2 && card.pairCount <= 3,
        '来源对子卡每页必须显示 2 至 3 对');
    else
      assert.equal(card.pairCount, 1, '单对例应单独成页');
    assert.equal(card.before.length, proof.N * proof.N);
    assert.equal(stable(card.before), stable(card.after), '来源卡不能提前定格');
    assert(card.title.includes('雷数相同'), '来源卡标题必须写结论');
  }

  const initial = Array.from(Core.parseRows(proof.N, proof.rows, false));
  const finalAfter = Array.from(trace.steps.at(-1).after);
  assert.equal(stable(finalCard.before), stable(initial));
  assert.equal(stable(finalCard.after), stable(finalAfter));
  assert.equal(finalCard.after[proof.target.cell], 0);
  assert.equal(finalCard.opts.letters.get(proof.target.cell), 'A');
  assert.equal(finalCard.opts.regionColors.get(proof.target.cell),
    finalCard.remainingColor === 'light' ? 'blue' : 'orange',
    '末卡目标 A 必须保留浅深底色');
  assert.equal(finalCard.references.clues.length, expected.clues,
    '末卡必须标出全部来源线索');

  const seenLetters = new Map(), seenColors = new Map();
  for (const card of rendered.cards) {
    const plain = stripHtml(card.title + ' ' + card.text);
    assert(!/组\s*[A-Z]/u.test(plain), '不得写成“组B/组C”：' + plain);
    assert(!/假设|反证|分类|枚举|矛盾|名额|容量|联立|模\s*2|[=+≤≥−×÷]/u.test(plain),
      '图卡出现禁用的公式或术语：' + plain);
    assert(!/(?:r\s*\+\s*c|第\s*\d+\s*[行列])/u.test(plain), '图卡不得出现坐标');
    assert(!/[?？]\s*$/u.test(stripHtml(card.title)), '标题必须是结论');
    assert(card.recordIndices.length > 0, '每张卡必须对应重放步骤');
    assert(String(card.figureCaption).includes('蓝底为浅色') &&
      String(card.figureCaption).includes('橙底为深色'),
    '图下必须注明蓝底浅色、橙底深色');
    assert(String(card.figureCaption).includes('同一字母'),
      '图下必须说明同字母属于同一组');
    const maps = assertCardGroups(card, proof);
    for (const [cell, letter] of maps.letters) {
      if (seenLetters.has(cell)) assert.equal(seenLetters.get(cell), letter,
        '同一格跨卡字母变化');
      seenLetters.set(cell, letter);
    }
    for (const [cell, color] of maps.colors) {
      if (seenColors.has(cell)) assert.equal(seenColors.get(cell), color,
        '同一格跨卡颜色变化');
      seenColors.set(cell, color);
    }
  }

  const analyzed = View.analyze(proof, trace);
  for (const pair of analyzed.pairs) {
    const sourceCard = source.find(card => (card.pairs || []).some(item =>
      item.clue === pair.clue.cell && sameCells(item.light, pair.light) &&
      sameCells(item.dark, pair.dark)));
    assert(sourceCard, '来源对子卡没有标出对应关系');
    assert(sourceCard.opts.clueBadges.has(pair.clue.cell), '来源卡缺少线索编号');
    const light = groupFor(sourceCard, pair.light);
    const dark = groupFor(sourceCard, pair.dark);
    const finalLight = groupFor(finalCard, pair.light);
    const finalDark = groupFor(finalCard, pair.dark);
    assert.deepEqual(finalLight, light, '末卡必须沿用来源格组的字母/底色');
    assert.deepEqual(finalDark, dark, '末卡必须沿用来源格组的字母/底色');
    assert(finalCard.references.clues.includes(pair.clue.cell) &&
      finalCard.opts.clueBadges.has(pair.clue.cell),
    '末卡必须再次标出来源线索编号');
    const lightWord = `${pair.light.length === 1 ? '浅色格' : '浅色'}${light.label}` +
      (pair.light.length === 1 ? '' : '区');
    const darkWord = `${pair.dark.length === 1 ? '深色格' : '深色'}${dark.label}` +
      (pair.dark.length === 1 ? '' : '区');
    const sourcePlain = stripHtml(sourceCard.text);
    assert(sourcePlain.includes(`${lightWord}和${darkWord}雷数相同`),
      '来源卡没有写出该对等雷数关系：' + sourcePlain);
    const finalPlain = stripHtml(finalCard.text);
    assert(finalPlain.includes(`${lightWord}和${darkWord}雷数相同`),
      '末卡没有重新写出该对等雷数关系：' + finalPlain);
    assert(!finalPlain.includes(`组${light.label}`) &&
      !finalPlain.includes(`组${dark.label}`), '单格与多格都不能写成“组B”');
  }

  const plainFinal = stripHtml(finalCard.text);
  assert(plainFinal.includes('恰好覆盖') || plainFinal.includes('正好覆盖'),
    '末卡必须说明覆盖目标线索全部未定格');
  assert(plainFinal.includes('略去'), '末卡必须说明略去等雷数浅深对');
  assert(rendered.text.includes('图下：蓝底为浅色，橙底为深色'),
    '文本图卡缺少图下颜色说明');
  assert(rendered.html.includes('wr-blue') && rendered.html.includes('wr-orange'),
    'HTML 图卡必须实际使用蓝/橙浅深底色');
  assert(/class="pc safe target wr wr-(?:blue|orange)/.test(rendered.html),
    '末卡 A 必须同时保留目标框和浅深底色');
  assert(rendered.html.includes('proof-wiki.html#n-color-network'),
    '图卡必须链接已有 n-color-network 条目');
  assert(!/undefined|NaN|\u0001|\u0002/.test(rendered.html + rendered.text));
  const covered = [...new Set(rendered.cards.flatMap(card => card.recordIndices))]
    .sort((a, b) => a - b);
  assert.deepEqual(covered, Array.from({ length: trace.steps.length },
    (_, index) => index), '图卡必须覆盖完整 trace');
  return rendered;
}

function checkPublic(proof, rendered, auditInput, auditResult) {
  const text = Prover.renderProofText(proof);
  const html = Prover.renderProofHtml(proof);
  assert(text.includes(stripHtml(rendered.cards[0].title)),
    '公共文本入口没有采用 N 零线视图');
  assert(text.includes('蓝底为浅色，橙底为深色'),
    '公共文本缺少蓝/橙图例');
  assert(html.includes('wr-blue') && html.includes('wr-orange'),
    '公共 HTML 没有给参与推理的未知格染浅深底色');
  assert(html.includes('proof-wiki.html#n-color-network'),
    '公共 HTML 必须保留 n-color-network Wiki 链接');
  assert(text.includes('A为空') || text.includes('余下的同色格全为空'),
    '公共文本必须保留空结论');
  const audit = Audit.auditProof(auditInput, auditResult);
  assert.equal(audit.classification, 'verified-simple-candidate',
    'audit 应把真实零线对子证书归为可读候选：' + audit.reason);
  assert(audit.flags.includes('checked-readable-relation:n.color-balance') ||
    audit.flags.includes('checked-readable-relation:n-network-cancel'),
  'audit 没有记录已检查的可读关系');
}

function localModels(N, rows, clues, variables) {
  const facts = Array.from(Core.parseRows(N, rows, false));
  const adj = Core.buildAdj(N);
  const models = [];
  for (let mask = 0; mask < (1 << variables.length); mask++) {
    const mines = new Set();
    for (let i = 0; i < variables.length; i++)
      if (mask & (1 << i)) mines.add(variables[i]);
    let ok = true;
    for (const clue of clues) {
      let signed = 0;
      for (const cell of adj[clue.cell]) {
        if (facts[cell] === Core.MINE ||
            (facts[cell] === Core.UNK && mines.has(cell)))
          signed += Engine.cancellationSign(N, cell, 'checker');
      }
      if (Math.abs(signed) !== clue.value) {
        ok = false;
        break;
      }
    }
    if (ok) models.push(mines);
  }
  return models;
}

function checkN6Necessity(ctx) {
  const facts = Array.from(Core.parseRows(6, ctx.rows, false));
  const adj = Core.buildAdj(6);
  const variables = sorted(ctx.clues.flatMap(clue =>
    adj[clue.cell].filter(cell => facts[cell] === Core.UNK)));
  const models = localModels(6, ctx.rows, ctx.clues, variables);
  assert.equal(models.length, 4, 'N6 局部应有四个完整模型');
  assert(models.every(mines => !mines.has(14)), 'N6 全局部模型中目标都必须为空');
  for (const omitted of ctx.clues) {
    const remaining = ctx.clues.filter(clue => clue.cell !== omitted.cell);
    const reduced = localModels(6, ctx.rows, remaining, variables);
    assert(reduced.some(mines => mines.has(14)),
      'N6 删去线索 ' + omitted.cell + ' 后必须允许目标为雷');
    const input = inputFor(ctx);
    input.evidence = input.evidence.filter(item => item.cell !== omitted.cell);
    const result = Prover.proveHint(input);
    assert.equal(result.ok, false, 'N6 删去必需线索后默认入口不得仍出证');
  }
}

function checkN5ModelsAndNecessity(ctx) {
  const facts = Array.from(Core.parseRows(5, ctx.rows, false));
  const variables = facts.flatMap((value, cell) => value === Core.UNK ? [cell] : []);
  assert.deepEqual(variables, [6, 7, 8, 11, 13, 16, 18]);
  const models = localModels(5, ctx.rows, ctx.clues, variables);
  assert.equal(models.length, 8, 'N5 推广盘必须恰有八个完整局部模型');
  assert(models.every(mines => !mines.has(18)), 'N5 全模型中目标 18 都为空');
  for (const omitted of ctx.clues) {
    const remaining = ctx.clues.filter(clue => clue.cell !== omitted.cell);
    const reduced = localModels(5, ctx.rows, remaining, variables);
    assert(reduced.some(mines => mines.has(18)),
      'N5 删去任一零线索后都必须允许目标为雷：' + omitted.cell);
    const input = inputFor(ctx);
    input.evidence = input.evidence.filter(item => item.cell !== omitted.cell);
    const result = Prover.proveHint(input);
    assert.equal(result.ok, false, 'N5 删去必需线索后默认入口不得仍出证');
  }
}

function externalPath(name) {
  return path.join(__dirname, '../../../14msv-proof-scan-data', name);
}

function checkExternal(name, current) {
  const file = externalPath(name);
  if (!fs.existsSync(file)) return null;
  const record = JSON.parse(fs.readFileSync(file, 'utf8'));
  const input = record.input || record.proverInput;
  const proof = record.result?.proof || record.proof;
  const trace = record.check?.trace;
  assert(input && proof, name + ' 缺少外部默认证书');
  assert.equal(stable(current.input), stable(input), name + ' 外部输入与 fixture 不一致');
  assert.equal(stable(current.proof.root), stable(proof.root),
    name + ' 当前默认入口与外部默认证书不一致');
  if (trace) {
    const checked = Certificate.verifyProof(clone(proof));
    assert.equal(checked.ok, true);
    assert.equal(stable(checked.trace), stable(trace),
      name + ' 外部完整 trace 与公共回放不一致');
    const rendered = View.render(proof, trace);
    assert(rendered.cards.length >= 2);
  }
  return record;
}

function rejectLabel(label, proof, trace) {
  const result = View.inspect(proof, trace);
  assert.equal(result.ok, false, '应拒绝 ' + label);
}

function checkRejections({ v2, v1, oldRecord }) {
  const p6 = v2.proof, t6 = v2.trace;
  const p5 = v1.proof, t5 = v1.trace;
  const reject = (label, proof, trace) => rejectLabel(label, proof, trace);

  reject('缺少 trace', p6, null);
  reject('只有 trace 步骤片段', p6, t6.steps[0]);
  const badTrace = clone(t6);
  badTrace.steps[0].after[0] = badTrace.steps[0].after[0] === 0 ? 1 : 0;
  reject('篡改后的 trace', p6, badTrace);
  reject('v1 trace 配 v2 证书', p6, t5);

  if (oldRecord?.proof) {
    const oldChecked = Certificate.verifyProof(clone(oldRecord.proof));
    assert.equal(oldChecked.ok, true);
    assert.equal(View.inspect(oldRecord.proof, oldChecked.trace).ok, true,
      '旧 N6 v1 对子证法仍应是可读的 n-network-cancel 特例');
    reject('只有 traceSteps 计数的旧记录', p6, { traceSteps: 1 });
  }

  for (const [label, mutate] of [
    ['total=0', proof => { proof.total = 0; }],
    ['total=1', proof => { proof.total = 1; }],
    ['quad 规则', proof => { proof.quad = true; }],
    ['balance 规则', proof => { proof.balance = true; }],
    ['multi 规则', proof => { proof.multi = true; }],
    ['imports', proof => {
      proof.root.imports = [{ kind: 'prop', scope: 'root', id: 1 }];
    }],
    ['assumptions', proof => {
      proof.root.assumptions = [{ kind: 'cell', cell: 14, val: 1 }];
    }],
    ['branches', proof => { proof.root.steps[0].children = [{}]; }],
    ['额外未授权线索', proof => { proof.clues.push({ cell: 0, value: 0 }); }],
    ['未授权零线读数', proof => {
      proof.root.steps[0].args.clue = { cell: 0, value: 0 };
    }],
    ['未解释算子', proof => {
      proof.root.steps[0].op = 'n.derived-count-not-supported';
    }],
  ]) {
    const bad = clone(p6);
    mutate(bad);
    reject(label, bad, t6);
  }

  const badArgs = clone(p6);
  badArgs.root.steps[3].args.clues = [{ cell: 1, value: 0 }];
  reject('combine 绕过平衡来源', badArgs, t6);

  for (const [label, mutate] of [
    ['网络 groups 自报篡改', proof => {
      proof.root.steps[0].rule.groups[0].cells = [17];
    }],
    ['网络 pin 改满额', proof => {
      proof.root.steps[0].rule.pins[0].count = 1;
    }],
    ['网络多 pin', proof => {
      proof.root.steps[0].rule.pins.push({ g: 1, count: 0 });
    }],
    ['网络结论越出余下同色格', proof => {
      proof.root.steps[0].conclusions.push({ cell: 6, val: 0 });
    }],
    ['网络未授权线索', proof => {
      proof.root.steps[0].rule.clues[0].cell = 0;
    }],
  ]) {
    const bad = clone(p5);
    mutate(bad);
    reject(label, bad, t5);
  }

  // Public replay accepts this complete proof because it contains one extra
  // valid combination before the fill.  The extra step is not an ancestor of
  // the target, so the strict reader must refuse the whole trace rather than
  // silently ignore it.
  const extraProof = clone(p6);
  extraProof.root.steps.splice(6, 0, {
    kind: 'operator',
    op: 'group-parity.combine',
    premises: [
      { kind: 'prop', scope: 'root', id: 1 },
      { kind: 'prop', scope: 'root', id: 3 },
    ],
    args: { clues: [] },
    claims: [{
      id: 7,
      prop: {
        theory: 'group-parity',
        body: { cells: [12, 13, 14], value: 0 },
      },
    }],
    children: [],
  });
  const extraChecked = Certificate.verifyProof(clone(extraProof));
  assert.equal(extraChecked.ok, true,
    '额外步骤反例必须由公共 Certificate 成功回放：' +
    (extraChecked.errors || []).join('；'));
  assert(extraChecked.trace.steps.length >
    Certificate.directGoalSteps(extraChecked.trace, extraProof.target).length,
  '额外步骤反例必须确实不进入目标祖先链');
  reject('公共回放成功但含未用额外步骤', extraProof, extraChecked.trace);

  // A real public n-network-cancel proof with an interleaving/flags offset is
  // not one of the pairwise cancellation cases accepted by this view.
  const widthRows = [
    '..F0...', '.......', '...0...',
    '..F0...', '.......', '.......', '.......',
  ];
  const widthInput = {
    N: 7,
    rows: widthRows,
    target: { cell: 30, value: 0 },
    cancellation: true,
    coloring: 'checker',
    evidence: [3, 17, 24].map(cell => ({
      kind: 'clue', cell, value: 0, cancellation: true, coloring: 'checker',
    })),
  };
  const widthRun = Prover.proveHint(widthInput);
  assert.equal(widthRun.ok, true, '真实宽组网络反例必须由默认入口生成');
  assert.equal(widthRun.proof.root.steps[0].rule?.type, 'n-network-cancel');
  const widthChecked = Certificate.verifyProof(clone(widthRun.proof));
  assert.equal(widthChecked.ok, true);
  reject('任意交错网络而非逐对相消', widthRun.proof, widthChecked.trace);

  // A real default/public trace with balanced known flags around the target.
  const balanced = {
    N: 7,
    rows: [
      '???????', '??0????', '??..F??', '???0F??',
      '??...??', '??0????', '???????',
    ],
    clues: [9, 37, 24].map(cell => ({ cell, value: 0 })),
    target: { cell: 32, value: 0 },
  };
  const flagsRun = runDefault(balanced, { version: 2, steps: 7 });
  assert.equal(flagsRun.trace.steps[2].reads.filter(read => read.val === 1).length, 2,
    '平衡旗公开 trace 应读取两面不同颜色的旗');
  const flagsRendered = View.render(flagsRun.proof, flagsRun.trace);
  assert(flagsRendered.cards.at(-1).text.includes('旗一样多'),
    '平衡旗应在末卡写成两色旗一样多');

  // Public replay accepts the unbalanced case, while this reader rejects it:
  // a zero clue with one dark flag and no light flag does not give two equal
  // unknown groups.
  const unbalanced = {
    N: 7,
    rows: [
      '?F?????', '?0?????', '??.0.??', '??.????',
      '???????', '???????', '???????',
    ],
    clues: [8, 17].map(cell => ({ cell, value: 0 })),
    target: { cell: 18, value: 0 },
  };
  const unbalancedRun = Prover.proveHint(inputFor(unbalanced));
  assert.equal(unbalancedRun.ok, true, '不平衡旗反例必须由默认入口生成');
  const unbalancedChecked = Certificate.verifyProof(clone(unbalancedRun.proof));
  assert.equal(unbalancedChecked.ok, true, '不平衡旗反例必须通过公共回放');
  reject('不平衡旗', unbalancedRun.proof, unbalancedChecked.trace);
}

function checkMultiCell() {
  const cases = [
    {
      name: 'v2 多格浅深组',
      N: 4,
      rows: ['.0.?', '.0.?', '...?', '0???'],
      clues: [1, 5, 12],
      target: 10,
      version: 2,
      ops: ['n.color-balance', 'n.color-balance', 'n.color-balance',
        'group-parity.combine', 'group-parity.combine',
        'group-parity.tight', 'count-fill'],
    },
    {
      name: 'v1 多格来源与多格余区',
      N: 5,
      rows: ['?...?', '0.0.0', '?...?', '?????', '?????'],
      clues: [5, 7, 9],
      target: 2,
      version: 1,
      ops: ['n-network-cancel'],
    },
  ];
  for (const tc of cases) {
    const ctx = {
      N: tc.N,
      n: tc.N * tc.N,
      rows: tc.rows,
      clues: tc.clues.map(cell => ({ cell, value: 0 })),
      target: { cell: tc.target, value: 0 },
    };
    const run = runDefault(ctx, {
      version: tc.version,
      ops: tc.ops,
      steps: tc.ops.length,
    });
    const rendered = checkView(run.proof, run.trace, {
      pairs: 2,
      clues: 3,
    });
    checkPublic(run.proof, rendered, run.input, run.result);
    const multiGroups = rendered.cards[0].groups.filter(group => group.cells.length > 1);
    assert(multiGroups.length >= 1, tc.name + ' 必须真的包含多格组');
    const finalGroups = rendered.cards.at(-1).groups;
    assert(finalGroups.some(group => group.cells.length > 1),
      tc.name + ' 末卡必须复述多格组');
    if (tc.version === 1) {
      const remainder = finalGroups.find(group => group.label === 'A');
      assert.equal(remainder.cells.length, 2, 'v1 推广应把两格余区共同标为 A');
    }
  }
}

function runFixture(ctx, fixture) {
  const run = runDefault(ctx, {
    version: fixture.version,
    ops: fixture.ops,
    steps: fixture.ops.length,
  });
  const rendered = checkView(run.proof, run.trace, {
    pairs: fixture.pairs,
    clues: ctx.clues.length,
  });
  checkPublic(run.proof, rendered, run.input, run.result);
  if (fixture.version === 2) checkN6Necessity(ctx);
  else checkN5ModelsAndNecessity(ctx);
  const external = checkExternal(fixture.external, run);
  return { run, rendered, external };
}

function fixtureContext(fixture) {
  const board = fixture.board;
  const N = board.rows.length;
  return {
    ...board,
    N,
    n: N * N,
    facts: Array.from(Core.parseRows(N, board.rows, false)),
  };
}

function main() {
  const fixture6 = require('./n6-11003-r3');
  const fixture5 = require('./n-zero-pairs-three-promoted');
  const ctx6 = fixtureContext(fixture6);
  const ctx5 = fixtureContext(fixture5);
  fixture6.context = ctx6;
  fixture5.context = ctx5;
  const n6 = runFixture(ctx6, {
    ...fixture6,
    version: 2,
    pairs: 2,
    ops: ['n.color-balance', 'n.color-balance', 'n.color-balance',
      'group-parity.combine', 'group-parity.combine',
      'group-parity.tight', 'count-fill'],
    external: 'n6-11003-r3-parent-default.json',
  });
  const n5 = runFixture(ctx5, {
    ...fixture5,
    version: 1,
    pairs: 3,
    ops: ['n-network-cancel'],
    external: 'n-four-zero-pairs-parent-default.json',
  });
  const oldFile = externalPath('n6-11003-r3-parent-record.json');
  const oldRecord = fs.existsSync(oldFile)
    ? JSON.parse(fs.readFileSync(oldFile, 'utf8')) : null;
  checkRejections({ v2: n6.run, v1: n5.run, oldRecord });
  checkMultiCell();
  console.log('PASS n-zero-pairs: 原 N6 v2 7步、推广 N5 v1 1步、' +
    '多格/平衡旗/rejected cases/公共 render+audit 全部通过');
}

if (require.main === module) {
  try {
    main();
  } catch (error) {
    console.error('FAIL:', error.stack || error.message || error);
    process.exitCode = 1;
  }
}

module.exports = {
  inputFor,
  runDefault,
  find,
  checkView,
  checkPublic,
  checkN5ModelsAndNecessity,
  checkN6Necessity,
  checkRejections,
  checkMultiCell,
  runFixture,
  localModels,
  stable,
  stripHtml,
};
