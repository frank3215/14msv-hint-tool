'use strict';
// Both admitted and unsupported families use the real no-options public search.
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const vm = require('node:vm');
const P = require('../prover.js');
const C = require('../proof_certificate.js');
const Core = require('../proof_core.js');
const Writer = require('../proof_view.js');
const Source = require('../proof_liar_count_source.js');
const OldView = require('../proof_liar_count_view.js');
const Composition = require('../proof_composition.js');
const V = require('../proof_liar_source_chain_view.js');
const cases = require('./l5-render-source-cases.js');
const strip = text => String(text).replace(/<[^>]*>/g, '');
const dataRoot = path.resolve(__dirname,
  '../../../14msv-proof-scan-data/frozen-replay-5fd42c8-cohort');
const inputsFile = path.join(dataRoot, 'inputs/L-5.jsonl');
const inputs = fs.existsSync(inputsFile) ? new Map(fs.readFileSync(inputsFile, 'utf8')
  .trim().split('\n').map(line => { const r = JSON.parse(line); return [r.id, r.proverInput]; })) : null;

function figure(html, N) {
  const values = Array(N * N).fill(undefined);
  for (const match of html.matchAll(
    /<div class="pc ([^"]+)" style="grid-row:(\d+);grid-column:(\d+)"/g)) {
    const cell = (Number(match[2]) - 1) * N + Number(match[3]) - 1;
    const classes = match[1].split(/\s+/);
    const value = classes.some(c => ['flag', 'mine'].includes(c)) ? 1
      : classes.some(c => ['known', 'q', 'hl', 'safe'].includes(c)) ? 0
        : classes.includes('blank') ? -1 : undefined;
    assert.notEqual(value, undefined);
    assert.equal(values[cell], undefined);
    values[cell] = value;
  }
  assert(values.every(v => v !== undefined), '每卡必须画出整盘');
  return values;
}
function checkHtml(html, cards, trace, N) {
  const parts = html.split(/(?=<div data-proof-(?:scope|number)=)/)
    .filter(part => /^<div data-proof-(?:scope|number)=/.test(part));
  assert.equal(parts.length, cards.length);
  parts.forEach((part, i) => assert.deepEqual(figure(part, N),
    trace.steps[cards[i].recordIndices.at(-1)].after));
}

function strict(proof, trace) {
  const reject = change => {
    const bad = structuredClone(trace); change(bad);
    assert.throws(() => V.render(proof, bad), /完整 trace 不一致/);
  };
  reject(t => { t.steps[0].index = 999; });
  reject(t => { t.steps[0].scope = 'root/other'; });
  reject(t => { t.imports.push({ kind: 'prop', scope: 'root/other', id: 1 }); });
  reject(t => { t.assumptions.push({ kind: 'cell', cell: proof.target.cell, val: 1 }); });
  reject(t => { t.steps[0].reads[0].val = -1; });
  reject(t => { t.steps[0].facts[0].content.body.value++; });
  reject(t => { t.steps.pop(); });
  reject(t => { delete t.steps[0]; });
  reject(t => { t.steps[0].step.args.extra = undefined; });
  reject(t => { t.steps[0].step.args = new Date(0); });
  reject(t => { t.steps[0].index = -0; });
  reject(t => { Object.setPrototypeOf(t.steps[0], { custom: true }); });
  reject(t => { Object.setPrototypeOf(t.imports, Object.create(Array.prototype)); });
  reject(t => { t.steps[Symbol('extra')] = true; });
  reject(t => { t.steps.extra = undefined; });
  reject(t => { Object.defineProperty(t.steps[0], 'index', { writable: false }); });
  reject(t => { Object.defineProperty(t.steps[0], 'index', { enumerable: false }); });
  reject(t => { Object.defineProperty(t.steps[0], 'index', { configurable: false }); });
  reject(t => { Object.defineProperty(t.steps[0], 'index', {
    enumerable: true, configurable: true, get() { throw new Error('不得读取篡改 getter'); },
  }); });
  reject(t => { Object.defineProperty(t.steps, 'length', { writable: false }); });
  const emptyArgs = trace.steps.findIndex(e => e.step.args && Reflect.ownKeys(e.step.args).length === 0);
  if (emptyArgs !== -1) {
    for (const replace of [() => new Date(0), () => new Map(), () => new Uint8Array(0),
      () => Object.create({ custom: true }), () => Object.create(null)])
      reject(t => { t.steps[emptyArgs].step.args = replace(); });
  }
  const spare = trace.after.findIndex(v => v === -1);
  for (const value of [0, 1]) {
    reject(t => { t.after[spare] = value; });
    reject(t => { t.steps.at(-1).after[spare] = value; });
  }
  const bad = structuredClone(trace); bad.status = 'open';
  for (const name of ['inspect', 'analyze', 'inspectTrace', 'html', 'text'])
    assert.throws(() => V[name](proof, bad), /完整 trace 不一致/);
  const invalid = structuredClone(proof);
  invalid.root.assumptions.push({ kind: 'cell', cell: spare, val: 1 });
  assert.throws(() => V.render(invalid, trace), /Certificate\.verifyProof 失败/);

  // A valid source not read by the goal is still a forbidden extra step.
  const extra = structuredClone(proof);
  const id = 1 + Math.max(...extra.root.steps.flatMap(s => (s.claims || []).map(c => c.id)));
  extra.root.steps.splice(extra.root.steps.length - 1, 0, {
    kind: 'operator', op: 'count.source', args: {},
    premises: [{ kind: 'capacity', cells: [spare] }],
    claims: [{ id, prop: { theory: 'count',
      body: { cells: [spare], side: 'max', value: 1 } } }], children: [],
  });
  const checked = C.verifyProof(extra);
  assert(checked.ok, checked.errors.join('；'));
  assert.throws(() => V.render(extra, checked.trace), /多余步骤/);

  if (proof.root.steps.some(s => s.kind !== 'operator')) {
    const rawReject = change => {
      const badProof = structuredClone(proof); change(badProof);
      const publicCheck = C.verifyProof(badProof);
      assert(publicCheck.ok, publicCheck.errors.join('；'));
      assert.throws(() => V.render(badProof, publicCheck.trace), /原 proof|完整 trace 不一致/);
    };
    rawReject(p => { Object.setPrototypeOf(p.root.steps.at(-1).rule, { custom: true }); });
    rawReject(p => { Object.defineProperty(p.root.steps.at(-1).rule, 'type', { writable: false }); });
    rawReject(p => { Object.defineProperty(p.root.steps.at(-1).rule, 'type', { configurable: false }); });
    rawReject(p => {
      const rule = p.root.steps.at(-1).rule, type = rule.type;
      Object.defineProperty(rule, 'type', { enumerable: true, configurable: true, get: () => type });
    });
    rawReject(p => { p.root.steps[Symbol('extra')] = true; });
    rawReject(p => { p.root.steps.extra = true; });
    rawReject(p => { Object.setPrototypeOf(p.root.imports, Object.create(Array.prototype)); });
    rawReject(p => { Object.setPrototypeOf(p.root.finish, { custom: true }); });
    rawReject(p => { p.root.extra = undefined; });
    const zeroClaim = proof.root.steps.findIndex(s =>
      s.claims?.some(c => Object.is(c.prop.body.value, 0)));
    if (zeroClaim !== -1) rawReject(p => {
      p.root.steps[zeroClaim].claims.find(c => Object.is(c.prop.body.value, 0)).prop.body.value = -0;
    });
    if (emptyArgs !== -1)
      for (const replace of [() => new Date(0), () => new Map(),
        () => Object.create({ custom: true })])
        rawReject(p => { p.root.steps[emptyArgs].args = replace(); });
    for (const change of [p => { delete p.root.steps[0]; },
      p => { p.root.finish = new Date(0); },
      p => { p.root.imports = new Map(); }]) {
      const badProof = structuredClone(proof); change(badProof);
      assert.throws(() => V.render(badProof, trace), /原 proof/);
    }
    if (emptyArgs !== -1) {
      const badProof = structuredClone(proof);
      badProof.root.steps[emptyArgs].args = new Uint8Array(0);
      assert.throws(() => V.render(badProof, trace), /原 proof/);
    }
  }
}

function publicRendering(proof, shown, trace) {
  const output = {};
  for (const [kind, method] of [['html', 'renderProofHtml'], ['text', 'renderProofText']]) {
    try { output[kind] = P[method](structuredClone(proof)); }
    catch (error) {
      assert.match(error.message, /^尚未支持的计数图卡：l\.count-source$/);
      output[kind + 'Pending'] = true;
    }
  }
  assert.equal(!!output.htmlPending, !!output.textPending);
  if (output.htmlPending) return 'pending';
  assert.equal(output.text.split('\n').slice(1, -1).length, shown.cards.length);
  shown.cards.forEach(card => assert(output.text.includes(strip(card.title))));
  checkHtml(output.html, shown.cards, trace, proof.N);
  return 'wired';
}

let cached;
function main() {
  if (cached) return cached;
  assert.equal(cases.filter(c => c.count).length, 20);
  assert.equal(cases.reduce((n, c) => n + (c.count || 0), 0), 1594);
  const accepted = [], rejected = [];
  for (const fixture of cases) {
    if (inputs) assert.deepEqual(fixture.input, inputs.get(fixture.id),
      '每族必须保留冻结原始 evidence/input');
    const input = structuredClone(fixture.input), before = structuredClone(input);
    const found = P.proveHint(input);
    assert(found.ok, fixture.id + ': ' + found.error);
    assert.deepEqual(input, before, '生产入口不得扩充证据或修改盘面');
    const proof = found.proof, checked = C.verifyProof(structuredClone(proof));
    assert(checked.ok, checked.errors.join('；'));
    const trace = checked.trace;
    assert.deepEqual(trace.steps.map(e => e.step.op || e.step.rule?.type), fixture.chain,
      '真实默认生产入口须自行找到本族链');
    assert.deepEqual(proof.clues,
      input.evidence.filter(e => e.kind === 'clue').map(({ cell, value }) => ({ cell, value })));
    assert.equal(proof.total, input.evidence.find(e => e.kind === 'total')?.value ?? null);
    assert.equal(proof.liar, true);
    for (const rule of ['multi', 'wall', 'cancellation', 'cross', 'p', 'e',
      'snake', 'balance', 'conn', 'domino', 'outside', 'quad', 'triple'])
      assert(!proof[rule], '不得扩展规则 evidence：' + rule);
    if (!fixture.supported) {
      assert.throws(() => V.render(proof, trace), /尚不解释|共同格与独有格/);
      rejected.push(fixture);
      console.log('REJECT reader ' + fixture.id + ' · ' + fixture.chain.join(' → '));
      continue;
    }
    const shown = V.render(proof, trace);
    assert(shown);
    assert.deepEqual(shown.cards.flatMap(c => c.recordIndices), trace.steps.map(e => e.index));
    assert.deepEqual(shown.items.flatMap(item => item.records.map(r => r.index)),
      trace.steps.map(e => e.index));
    shown.cards.forEach(card => {
      assert.deepEqual(card.before, trace.steps[card.recordIndices[0]].before);
      assert.deepEqual(card.after, trace.steps[card.recordIndices.at(-1)].after);
      assert(!/名额|容量|枚举|联立|反证|分类|[+−≤≥]/.test(strip(card.title + card.text)));
      assert(card.references.clues.every(cell => proof.clues.some(c => c.cell === cell)));
      assert(card.references.singles.every(c => card.before[c] === -1),
        '字母只命名当前未知格，旗与已知空格保持盘面事实');
      assert(card.references.groups.every(cells => cells.length > 1),
        '单格来源、共同格和结论必须用字母，不能当色区');
      const sentences = strip(card.text).split('。').map(s => s.trim()).filter(Boolean);
      assert.equal(new Set(sentences).size, sentences.length, '同卡不重复拼接同一句结论');
      assert(!/绿框|至少有\s*0\s*颗雷/.test(strip(card.title + card.text)),
        '标题和引用只写格子及有内容的结论，单格不带绿框称呼');
      assert(!/前卡格组|重标|每组都必须有/.test(strip(card.text)),
        '引用简短；唯一交集逐个说明雷或空，不把单组叫每组');
      if (card.text.includes('data-proof-ref='))
        assert(/由结论|按本图配色，结论/.test(strip(card.text)),
          '同组稳定引用，拆分组按本图配色简短引用');
      for (const record of shown.items.find(item => item.card === card).records) {
        if (record.op !== V.OP) continue;
        assert(strip(card.text).includes(`已有 ${record.info.flags.length} 颗确定的雷`));
        assert(strip(card.text).includes(`至多有 ${record.info.flags.length + record.info.cells.length} 颗雷`));
        if (record.info.allowed.length === 2)
          assert(strip(card.text).includes('[L] 规则允许的读数关系'));
        else assert(/不符合盘面|不能是实际雷数/.test(strip(card.text)));
      }
    });
    if (fixture === cases[0]) {
      assert.equal(strip(shown.cards[0].title), 'A为空');
      assert.deepEqual(shown.cards[0].recordIndices, [0, 1]);
      assert(shown.cards[0].references.singles.includes(proof.target.cell));
      assert.equal(shown.cards[0].references.groups.length, 0);
      assert.equal((strip(shown.cards[0].text).match(/因此A为空/g) || []).length, 0,
        '来源正文保留实际读数与排除理由，不复述标题');
    }
    assert.equal(shown.cards.at(-1).after[proof.target.cell], proof.target.value);
    assert.equal(V.html(proof, trace), shown.html);
    assert.equal(V.text(proof, trace), shown.text);
    checkHtml(shown.html, shown.cards, trace, proof.N);
    if (fixture.promotion) {
      assert.equal(shown.cards.length, 1);
      assert.deepEqual(shown.cards[0].recordIndices, [0, 1]);
      assert.equal((strip(shown.cards[0].text).match(/因此/g) || []).length, 0,
        'L 来源与直接 fill 合卡由标题收束，正文不重复结论');
      const source = shown.analysis.records[0];
      assert.equal(source.info.cells.length, 3);
      assert.deepEqual(source.info.remaining, fixture.promotion === 'mine-group' ? [3] : [0]);
      if (fixture.promotion === 'safe-group') assert.equal(source.info.flags.length, 1);
      assert(source.info.cells.every(c => shown.cards[0].opts.regionColors.has(c)));
      assert(!source.info.cells.every(c => shown.cards[0].opts.letters.has(c)),
        '多格推广必须用组色而非逐格字母');
    }
    const wiring = publicRendering(proof, shown, trace);
    accepted.push({ fixture, proof, trace, shown, wiring });
    console.log('PASS reader ' + fixture.id + ' · cards=' + shown.cards.length +
      ' · ' + JSON.stringify(shown.cards.map(c => c.recordIndices)));
  }
  strict(accepted[0].proof, accepted[0].trace);
  const hybrid = accepted.find(r => r.proof.root.steps.some(s => s.kind !== 'operator') &&
    r.proof.root.steps.some(s => s.args && Reflect.ownKeys(s.args).length === 0));
  assert(hybrid, '必须保留带空 args 的真实 hybrid 接受例');
  strict(hybrid.proof, hybrid.trace);
  const browser = { HintProofCore: Core, HintProofView: Writer,
    HintProofCertificate: C, HintProofLiarCountSource: Source,
    HintProofLiarCountView: OldView, HintProofComposition: Composition, structuredClone };
  browser.self = browser;
  vm.runInNewContext(fs.readFileSync(require.resolve('../proof_liar_source_chain_view.js'), 'utf8'),
    browser);
  assert(Object.isFrozen(browser.HintProofLiarSourceChainView));
  assert.equal(browser.HintProofLiarSourceChainView.OP, V.OP);
  for (const name of ['inspect', 'analyze', 'inspectTrace', 'render', 'html', 'text'])
    assert.equal(typeof browser.HintProofLiarSourceChainView[name], 'function');
  console.log('PASS complete replay · exact fields, all records, extra-source rejection, native flags, HTML after');
  console.log(accepted.some(r => r.wiring === 'pending')
    ? 'PENDING parent public Algebra/Audit/page wiring' : 'PASS parent public Prover HTML/text wiring');
  cached = { accepted, rejected };
  return cached;
}
const representative = cases[0];
function remainderWriting() {
  const fixture = cases.find(c => c.id.endsWith('8898@r11'));
  assert(fixture);
  if (inputs) assert.deepEqual(fixture.input, inputs.get(fixture.id));
  const input = structuredClone(fixture.input), before = structuredClone(input);
  const found = P.proveHint(input);
  assert(found.ok, found.error);
  assert.deepEqual(input, before);
  assert.deepEqual(found.proof.clues, input.evidence.filter(e => e.kind === 'clue')
    .map(({ cell, value }) => ({ cell, value })));
  const checked = C.verifyProof(found.proof);
  assert(checked.ok, checked.errors.join('；'));
  const shown = V.render(found.proof, checked.trace);
  assert.equal(shown.cards.length, 2);
  assert.deepEqual(shown.cards.map(c => c.recordIndices), [[0, 1], [2]]);
  assert.deepEqual(shown.cards.flatMap(c => c.recordIndices), checked.trace.steps.map(e => e.index));
  const { whole, part, result } = shown.analysis.records[2].remainder;
  assert.deepEqual([whole.side, part.side, result.side], ['exact', 'exact', 'exact']);
  assert.deepEqual([whole.value, part.value, result.value], [4, 1, 3]);
  const text = strip(shown.cards[1].text);
  assert.match(text, /整组[^。]*恰有 4 颗雷，其中[^。]*恰有 1 颗雷，所以余下的[^。]*全是雷。/);
  assert(!/共同格.*至少|其中.*已经至少/.test(text),
    'exact 余量必须保留子组上下界，不能只用至少一雷推出剩余全雷');
  shown.cards.forEach(card => {
    assert.deepEqual(card.before, checked.trace.steps[card.recordIndices[0]].before);
    assert.deepEqual(card.after, checked.trace.steps[card.recordIndices.at(-1)].after);
  });
  checkHtml(shown.html, shown.cards, checked.trace, found.proof.N);
  assert.equal(publicRendering(found.proof, shown, checked.trace), 'wired',
    '代表必须走公共 Prover HTML/text');
  console.log('PASS 8898@r11 exact remainder · public HTML/text · cards=2 · [[0,1],[2]]');
  console.log(text);
  return { fixture, proof: found.proof, trace: checked.trace, shown };
}
module.exports = {
  main, remainderWriting,
  board: { rows: representative.input.rows, liar: true,
    clues: representative.input.evidence.map(({ cell, value }) => ({ cell, value })),
    evidence: representative.input.evidence, target: representative.input.target },
  uses: ['l.count-source', 'count-fill'],
  find: () => main().accepted[0].proof.root,
};
if (require.main === module) process.argv.includes('--remainder-writing') ? remainderWriting() : main();
