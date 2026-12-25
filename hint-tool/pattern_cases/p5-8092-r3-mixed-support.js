'use strict';

const assert = require('node:assert/strict');
const crypto = require('node:crypto');
const fs = require('node:fs');

const Wall2 = require('../wall2_core.js');
const Core = require('../proof_core.js');
const State = require('../proof_state.js');
const Certificate = require('../proof_certificate.js');
const Saturation = require('../proof_p_arc_saturation.js');
const Cards = require('../proof_p_arc_saturation_view.js');
const View = require('../proof_view.js');
const Prover = require('../prover.js');
const Audit = require('../scan_proof_audit.js');

const SOURCE_JSONL =
  '/home/cgf/文档/GitHub/14msv-proof-scan-data/supplemental-5439f06/P-5/hints.jsonl';
const PARENT_BASELINE =
  '/home/cgf/文档/GitHub/14msv-proof-scan-data/s-p-next-parent-baseline-258d339.json';

const plain = value => String(value).replace(/<[^>]*>/g, '');
const same = (a, b) => JSON.stringify(a) === JSON.stringify(b);
const sha256 = value => crypto.createHash('sha256').update(value).digest('hex');

function frozenRecord(line) {
  const records = fs.readFileSync(SOURCE_JSONL, 'utf8').trim().split(/\r?\n/);
  return JSON.parse(records[line - 1]);
}

function context(board) {
  const N = board.rows.length;
  assert(Core.validRows(N, board.rows), '盘面 rows 无效');
  assert(Core.validTarget(board.target, N * N), '目标格无效');
  const facts = Array.from(Core.parseRows(N, board.rows));
  assert.equal(facts[board.target.cell], -1, '目标必须仍未翻开');
  return {
    N,
    n: N * N,
    rows: board.rows.slice(),
    p: board.p === true,
    clues: structuredClone(board.clues),
    facts,
    adj: Core.buildAdj(N),
    target: { ...board.target },
    version: 2,
  };
}

function boardFromInput(input) {
  return {
    rows: input.rows.slice(),
    p: input.p === true,
    clues: input.evidence.filter(item => item?.kind === 'clue')
      .map(({ cell, value }) => ({ cell, value })),
    target: { ...input.target },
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
  // Deliberately call the production entry without options or a precomputed plan.
  const result = Prover.proveHint(structuredClone(input));
  assert.equal(result.ok, true, result.error || '默认 Prover.proveHint 未找到证明');
  assert.equal(result.proof?.mode, 'direct', '默认入口应返回直接证明');
  const checked = Prover.verifyProof(result.proof);
  assert.equal(checked.ok, true, (checked.errors || []).join('；'));
  assert.equal(checked.trace?.status, 'proved');
  assert.equal(checked.trace.steps.length, 1, 'P 混合段饱和证明应为一步');
  assert.equal(checked.trace.assumptions.length, 0);
  assert.equal(checked.trace.steps[0].step.op, Saturation.OP);
  return { input, result, checked };
}

function find(ctx, initial, target) {
  assert(same(Array.from(initial), ctx.facts), '正例 finder 必须从盘面初始事实出发');
  const { input, result, checked } = publicProof(ctx, target);
  const rendered = Cards.render(ctx, checked.trace);
  assert.equal(rendered.cards.length, 2);
  assert(Prover.renderProofHtml(result.proof).includes(rendered.cards[1].text));
  assert(Prover.renderProofText(result.proof).includes(
    plain(rendered.cards[1].text.replace(/<br>/g, ' '))));
  return result.proof.root;
}

function checkFixture(fixture, label) {
  const ctx = context(fixture.board);
  const { input, result, checked } = publicProof(ctx, ctx.target);
  const atom = checked.trace.steps[0];
  assert.equal(atom.step.op, fixture.op);
  assert.equal(atom.step.premises.length, 0);
  assert.equal(atom.step.children.length, 0);
  assert.deepEqual(atom.step.claims.map(claim => claim.prop.body), fixture.expected);

  const snapshot = State.snapshot(State.createState(ctx, ctx.facts));
  const info = Saturation.analyze(ctx, snapshot, atom.step.args.clue);
  assert(info?.saturated, `${label} 饱和前提应成立`);
  assert.equal(info.totalMax, fixture.totalMax);
  assert.equal(info.attainable, true);
  assert.deepEqual(info.fixedRuns.map(run => run.cells), fixture.fixedRuns);
  assert.deepEqual(info.arcs.map(arc => arc.cells), fixture.arcs);
  assert.deepEqual(info.arcs.filter(arc => arc.mixed).map(arc => arc.cells),
    fixture.mixedArcs);
  assert.deepEqual(info.claims, fixture.expected);
  assert(info.claims.every(claim => ctx.facts[claim.cell] === -1),
    `${label} 只能声明当前未知格`);

  const noTotal = new Proxy(ctx, {
    get(object, key) {
      assert.notEqual(key, 'total', 'P 饱和算子不得读取总雷数');
      assert.notEqual(key, 'adj', 'P 饱和算子必须自行计算八邻环');
      return object[key];
    },
  });
  assert(Saturation.check(noTotal, snapshot, {
    step: atom.step, claims: atom.step.claims, premises: [],
  }));
  assert([...Saturation.generate(noTotal, snapshot)].some(step =>
    step.op === Saturation.OP &&
    same(step.claims.map(claim => claim.prop.body), fixture.expected)));

  const rendered = Cards.render(ctx, checked.trace);
  assert.equal(rendered.cards.length, 2, `${label} 应生成两张卡`);
  const [card1, card2] = rendered.cards;
  const analyzed = rendered.items[0].analysis;
  const unknownNeeded = analyzed.arcs.reduce((sum, arc) => sum + arc.maxGroups, 0);
  const onlyMixed = analyzed.arcs.length === 1 && analyzed.arcs[0].mixed
    ? analyzed.arcs[0] : null;
  let expectedTitle1;
  if (onlyMixed) {
    const color = card1.opts.regionColors.get(onlyMixed.cells[0]);
    const name = View.PROOF_REGION_NAMES[color];
    const needed = `${name}必须形成 ${onlyMixed.maxGroups} 组雷`;
    expectedTitle1 = analyzed.fixedRuns.length
      ? `已知雷段已占 ${analyzed.fixedRuns.length} 组，${needed}`
      : needed;
  } else {
    expectedTitle1 = analyzed.fixedRuns.length
      ? `已知雷段已占 ${analyzed.fixedRuns.length} 组，含未知格的段必须形成 ${unknownNeeded} 组`
      : `含未知格的段必须形成 ${unknownNeeded} 组`;
  }
  assert.equal(plain(card1.title), expectedTitle1);
  const mines = analyzed.conclusions.filter(item => item.val === 1)
    .map(item => card2.opts.letters.get(item.cell));
  const safes = analyzed.conclusions.filter(item => item.val === 0)
    .map(item => card2.opts.letters.get(item.cell));
  assert.equal(plain(card2.title), [
    mines.length ? `${mines.join('、')}是雷` : '',
    safes.length ? `${safes.join('、')}为空` : '',
  ].filter(Boolean).join('，'));

  const text1 = plain(card1.text);
  const text2 = plain(card2.text);
  assert.match(text1, /未知格/);
  assert.match(text1, /最多形成 \d+ 组雷/);
  assert.match(text1, /每组雷至少占一格/);
  assert.match(text1, /相邻两组之间至少要隔一个空格/);
  assert.equal((text1.match(/把旗和未知格所在的整段一起看/g) || []).length, 1);
  assert(!/环上有已有旗/.test(text1));
  assert(!/是雷|为空|奇数长度段|雷、空、雷|这一关系的通用说明/.test(text1),
    `${label} 第一卡不能提前写出具体雷空或奇数交替`);
  assert(text2.startsWith('前一步已说明每一段都已形成最多的雷组。'));
  assert.match(text2, /奇数长度段达到最多组数时/);
  assert.match(text2, /雷、空、雷/);
  assert(!/\[P\]|读数是|逐段看|最多形成|各段最多组数的合计/.test(text2),
    `${label} 第二卡不能重复第一卡的组数上限说明`);
  assert(card2.text.includes('proof-wiki.html#p-mixed-segments'));
  assert(!/永远|永久/.test(text2), `${label} 不能把偶数混合段一概说成永不定值`);
  assert(!/名额|容量|份雷计数|反证|假设|分类|枚举|逐项|全部布局|联立|undefined|NaN/
    .test(rendered.text), `${label} 正文含禁用说法或异常文字`);
  assert(!/第\s*\d+\s*[行列]/.test(rendered.text), `${label} 正文不能写棋盘坐标`);

  assert.deepEqual(card1.after, atom.before);
  assert.equal(card1.opts.newCells.size, 0);
  assert.equal(card2.opts.newCells.size, analyzed.conclusions.length);
  for (const item of analyzed.conclusions)
    assert(card2.opts.letters.has(item.cell), '每个推出格必须有单格字母');

  for (const card of [card1, card2]) {
    assert.equal(card.role, 'derive');
    assert.equal(card.scope, 'root');
    assert(card.opts.clueBadges.has(ctx.clues[0].cell), '两张卡都必须标出线索序号');
    for (const arc of analyzed.arcs) {
      const unknownCells = arc.cells.filter(cell => analyzed.before[cell] === -1);
      assert(unknownCells.every(cell => card.opts.letters.has(cell)),
        '两张卡都要给含未知格段里的每个未知格标字母');
      for (const cell of arc.cells.filter(c => analyzed.before[c] === 1)) {
        assert.equal(card.after[cell], 1);
        assert.equal(card.opts.newCells.has(cell), false);
      }
      if (arc.length > 1) {
        assert(arc.cells.every(cell => card.opts.regionColors.has(cell)),
          '多格含未知段必须整段染色');
        assert.equal(new Set(arc.cells.map(cell =>
          card.opts.regionColors.get(cell))).size, 1,
        '同一段必须染成一种颜色');
      }
    }
    assert.match(card.figureCaption, /^<div class="p-arc-cut-caption" /);
    if (analyzed.arcs.some(arc => arc.mixed &&
        arc.cells.some(cell => analyzed.before[cell] === 1)))
      assert.match(plain(card.figureCaption), /含未知格段内的已知雷/);
  }
  for (const arc of analyzed.arcs.filter(arc => arc.length > 1)) {
    const first = card1.opts.regionColors.get(arc.cells[0]);
    const second = card2.opts.regionColors.get(arc.cells[0]);
    assert.equal(first, second, '同一段在两张卡中的颜色必须一致');
  }
  assert.equal((rendered.html.match(/p-arc-max-saturation-card/g) || []).length, 2);
  assert.match(rendered.html, /pbadge/);
  assert.match(rendered.html, /target/);
  assert.match(rendered.html, /wr-/);

  assert(Prover.renderProofHtml(result.proof).includes(card1.text));
  assert(Prover.renderProofHtml(result.proof).includes(card2.text));
  assert(Prover.renderProofText(result.proof).includes(
    plain(card1.text.replace(/<br>/g, ' '))));
  assert(Prover.renderProofText(result.proof).includes(
    plain(card2.text.replace(/<br>/g, ' '))));

  assert.throws(() => Cards.render(ctx, atom), /完整 trace/);
  const badAfter = structuredClone(checked.trace);
  badAfter.steps[0].after[ctx.target.cell] = 1 - ctx.target.value;
  assert.throws(() => Cards.render(ctx, badAfter), /步骤后的盘面与声明不符/);
  const missingRead = structuredClone(checked.trace);
  missingRead.steps[0].reads.pop();
  assert.throws(() => Cards.render(ctx, missingRead), /读取记录/);

  const audit = Audit.auditProof(JSON.parse(JSON.stringify(input)), result);
  assert.equal(audit.verified, true, audit.reason);
  assert.equal(audit.classification, 'verified-simple-candidate', audit.reason);
  assert.equal(audit.renderedCardCount, 2);
  assert.deepEqual(audit.cardMetric.cards.map(card => plain(card.title)),
    [plain(card1.title), plain(card2.title)]);
  return { atom, card1, card2, checked, info, rendered, result, text1, text2 };
}

function linearGroups(bits) {
  let groups = 0;
  let previous = 0;
  for (const bit of bits) {
    if (bit === 1 && previous === 0) groups++;
    previous = bit;
  }
  return groups;
}

function circularGroups(bits) {
  if (bits.every(bit => bit === 1)) return 1;
  return bits.reduce((sum, bit, index) =>
    sum + (bit === 1 && bits[(index + 7) % 8] === 0 ? 1 : 0), 0);
}

function ringStatuses(input) {
  const state = [...input.rows.join('')].map(ch =>
    ch === '.' ? -1 : ch === 'F' ? 1 : 0);
  const clue = input.evidence.find(item => item?.kind === 'clue');
  return Wall2.ring(input.N, clue.cell).map(cell => cell < 0 ? 0 : state[cell]);
}

function modelsForRing(statuses, reading) {
  const result = [];
  for (let mask = 0; mask < 256; mask++) {
    const bits = Array.from({ length: 8 }, (_, index) => (mask >> index) & 1);
    if (statuses.some((value, index) => value !== -1 && value !== bits[index]))
      continue;
    if (circularGroups(bits) === reading) result.push(bits);
  }
  return result;
}

function oneSegmentCase(states, reading) {
  const N = 3;
  const ring = Wall2.ring(N, 4);
  const st = Array(N * N).fill(0);
  states.forEach((value, index) => { st[ring[index + 1]] = value; });
  const rowOf = start => {
    let row = '';
    for (let column = 0; column < N; column++) {
      const cell = start + column;
      row += cell === 4 ? String(reading) :
        st[cell] === -1 ? '.' : st[cell] === 1 ? 'F' : '?';
    }
    return row;
  };
  const ctx = {
    N,
    rows: [rowOf(0), rowOf(3), rowOf(6)],
    p: true,
    clues: [{ cell: 4, value: reading }],
  };
  const s = { version: 2, st, facts: [], scope: 'root' };
  return { ctx, s, info: Saturation.analyze(ctx, s, { cell: 4, value: reading }) };
}

function checkClosedForm() {
  let checked = 0;
  for (let length = 1; length <= 7; length++) {
    const upper = Math.ceil(length / 2);
    const maximal = [];
    for (let mask = 0; mask < 1 << length; mask++) {
      const bits = Array.from({ length }, (_, index) => (mask >> index) & 1);
      if (linearGroups(bits) === upper) maximal.push({ mask, bits });
    }
    for (let flagMask = 0; flagMask < 1 << length; flagMask++) {
      const allFlags = flagMask === (1 << length) - 1;
      const states = Array.from({ length }, (_, index) =>
        (flagMask >> index) & 1 ? 1 : -1);
      const reading = allFlags ? 1 : upper;
      const { ctx, s, info } = oneSegmentCase(states, reading);
      assert(info, '有切口的一整段应被识别');
      if (allFlags) {
        assert.equal(info.fixedRuns.length, 1);
        assert.equal(info.fixedRuns[0].maxGroups, 1);
        assert.equal(info.arcs.length, 0);
        assert.equal(info.attainable, true);
        assert.equal(info.saturated, false);
        assert.deepEqual(info.claims, []);
        checked++;
        continue;
      }
      const possible = maximal.filter(model => (model.mask & flagMask) === flagMask);
      assert.equal(info.attainable, possible.length > 0,
        `长度 ${length}，旗位 ${flagMask}`);
      assert.equal(info.readingAtMax, true);
      assert.equal(info.saturated, info.attainable);
      if (!info.attainable) {
        assert.deepEqual(info.claims, []);
        assert.equal(Saturation.check(ctx, s, {
          step: {
            kind: 'operator', op: Saturation.OP, args: { clue: { cell: 4, value: reading } },
            premises: [], children: [], claims: [],
          },
          claims: [], premises: [],
        }), false);
      } else if (length % 2 === 0) {
        assert.deepEqual(info.claims, [], '偶数混合段不由本算子逐格输出');
      } else {
        const expected = states.flatMap((value, index) =>
          value === -1 ? [{ cell: Wall2.ring(3, 4)[index + 1], val: index % 2 === 0 ? 1 : 0 }] : [])
          .sort((a, b) => a.cell - b.cell);
        assert.deepEqual(info.claims, expected);
        for (const model of possible) {
          for (const claim of info.claims) {
            const slot = Wall2.ring(3, 4).indexOf(claim.cell);
            assert.equal(model.bits[slot - 1], claim.val);
          }
        }
      }
      checked++;
    }
  }
  return checked;
}

function checkBoundaries() {
  const incompatibleOdd = oneSegmentCase([-1, 1, -1], 2).info;
  assert.equal(incompatibleOdd.attainable, false);
  assert.equal(incompatibleOdd.saturated, false);
  assert.deepEqual(incompatibleOdd.claims, []);

  const evenBlocked = oneSegmentCase([-1, 1, 1, -1], 2).info;
  assert.equal(evenBlocked.attainable, false);
  assert.equal(evenBlocked.saturated, false);
  assert.deepEqual(evenBlocked.claims, []);

  const evenForced = oneSegmentCase([1, 1, -1, -1], 2).info;
  assert.equal(evenForced.attainable, true);
  assert.equal(evenForced.saturated, true);
  assert.deepEqual(evenForced.claims, [], '即使偶数段被旗限定，本算子仍不输出逐格结论');
  const evenModels = modelsForRing([0, 1, 1, -1, -1, 0, 0, 0], 2);
  assert.equal(evenModels.length, 1);
  assert.deepEqual(evenModels[0], [0, 1, 1, 0, 1, 0, 0, 0],
    '独立模型确认偶数混合段未必多解，但本算子不接管其逐格推断');

  const singleMixed = oneSegmentCase([1, -1, -1, -1, 1, -1, -1], 4);
  assert(singleMixed.info.saturated);
  assert.equal(singleMixed.info.arcs.length, 1);
  assert.equal(singleMixed.info.arcs[0].mixed, true);
  assert.equal(singleMixed.info.fixedRuns.length, 0);
  assert([...Saturation.generate(singleMixed.ctx, singleMixed.s)].some(step =>
    step.op === Saturation.OP), '单混合弧不能被无旗去重吞掉');

  const singlePure = oneSegmentCase([-1, -1, -1], 2);
  assert.equal(singlePure.info.saturated, true);
  assert.equal(singlePure.info.arcs.length, 1);
  assert.equal(singlePure.info.arcs[0].mixed, false);
  assert(![...Saturation.generate(singlePure.ctx, singlePure.s)].some(step =>
    step.op === Saturation.OP), '单条无旗未知弧继续由旧奇弧算子负责');

  const noCut = {
    N: 3,
    rows: ['...', '.2.', '...'],
    p: true,
    clues: [{ cell: 4, value: 2 }],
  };
  const noCutState = Array(9).fill(-1);
  noCutState[4] = 0;
  assert.equal(Saturation.analyze(noCut, {
    version: 2, st: noCutState, facts: [], scope: 'root',
  }, { cell: 4, value: 2 }), null);
}

function checkCheckerRejections(original) {
  const ctx = context(boardFromInput(original));
  const snapshot = State.snapshot(State.createState(ctx, ctx.facts));
  const { checked } = publicProof(ctx, ctx.target);
  const validStep = checked.trace.steps[0].step;

  const wrongReading = structuredClone(validStep);
  const lowered = structuredClone(boardFromInput(original));
  lowered.rows[3] = '...F2';
  lowered.clues[0].value = 2;
  const loweredCtx = context(lowered);
  assert.equal(Saturation.check(loweredCtx,
    State.snapshot(State.createState(loweredCtx, loweredCtx.facts)),
    { step: wrongReading, claims: wrongReading.claims, premises: [] }), false);

  const knownFlagClaim = structuredClone(validStep);
  knownFlagClaim.claims = [{
    id: 1,
    prop: { theory: 'bool', body: { cell: 18, val: 1 } },
  }];
  assert.equal(Saturation.check(ctx, snapshot, {
    step: knownFlagClaim, claims: knownFlagClaim.claims, premises: [],
  }), false, '已知旗不能被声明为本算子推出的新未知格');
}

function checkSingletonView(ctx, proof) {
  const { input, result, checked } = proof;
  const atom = checked.trace.steps[0];
  const used = Certificate.directGoalSteps(checked.trace, ctx.target);
  assert.equal(used.length, 1, '目标读取链应包含这一完整 P 步骤');
  assert.equal(used[0].step.op, Saturation.OP);
  assert.equal(checked.trace.steps.length, 1);
  assert.equal(checked.trace.assumptions.length, 0);
  assert.equal(atom.children.length, 0);
  const rendered = Cards.render(result.proof, checked.trace);
  assert.equal(rendered.cards.length, 1, '全部未知段为单格时应收束为一张卡');
  const card = rendered.cards[0];
  const info = rendered.items[0].analysis;
  assert(info.arcs.length > 0 && info.arcs.every(arc => arc.length === 1));
  assert.deepEqual(card.after, atom.after);
  assert.deepEqual(checked.trace.after, atom.after);
  assert.deepEqual([...card.opts.newCells].sort((a, b) => a - b),
    atom.step.claims.map(claim => claim.prop.body.cell).sort((a, b) => a - b));
  assert.equal(card.after[ctx.target.cell], ctx.target.value);
  assert.equal(card.number, 1);
  assert.equal(card.scope, 'root');
  assert.equal(card.role, 'derive');
  assert(card.opts.clueBadges.has(atom.step.args.clue.cell));
  const letters = info.conclusions.map(claim => card.opts.letters.get(claim.cell));
  assert(letters.every(Boolean), '单格新结论必须逐格标字母');
  assert.equal(plain(card.title), `${letters.join('、')}是雷`);
  const text = plain(card.text);
  assert.match(text, new RegExp(`要求环上共有 ${info.clue.value} 组雷`));
  assert.match(text, /最多形成 1 组雷/);
  assert(text.includes(`因此${plain(card.title)}。`));
  assert(!/奇数|偶数|交替|前一步|所以|名额|容量|反证|假设|分类/.test(text),
    '单格卡只解释眼前的组数和直接雷结论');
  if (info.conclusions.length === 1) {
    assert.equal((text.match(/是雷/g) || []).length, 1,
      '单未知格正文只写一次雷结论');
    assert.match(text, /其余只有A未定/);
  } else {
    assert.match(text, /每格最多形成 1 组雷/);
    assert.match(text, /这些格各形成 1 组雷/);
  }
  for (const arc of info.arcs)
    assert(card.opts.letters.has(arc.cells[0]));
  for (const run of info.fixedRuns) {
    for (const cell of run.cells) {
      assert.equal(card.after[cell], 1);
      assert.equal(card.opts.newCells.has(cell), false, '已有旗不能成为新结论');
    }
    if (run.length === 1) {
      assert(card.opts.letters.has(run.cells[0]));
    } else {
      assert(run.cells.every(cell => card.opts.regionColors.has(cell)));
      assert.equal(new Set(run.cells.map(cell =>
        card.opts.regionColors.get(cell))).size, 1);
      assert(run.cells.every(cell => !card.opts.letters.has(cell)),
        '多旗段应整组引用');
      assert(card.references.groups.some(group =>
        group.length === run.length && run.cells.every(cell => group.includes(cell))));
    }
  }
  assert.deepEqual(atom.reads.map(read => read.cell),
    [...new Set([atom.step.args.clue.cell,
      ...Wall2.ring(ctx.N, atom.step.args.clue.cell).filter(cell => cell >= 0)])]
      .sort((a, b) => a - b));
  const html = Prover.renderProofHtml(result.proof);
  const publicText = Prover.renderProofText(result.proof);
  assert(html.includes(card.text));
  assert(publicText.includes(plain(card.text.replace(/<br>/g, ' '))));
  assert.equal((html.match(/p-arc-max-saturation-card/g) || []).length, 1);
  assert(!publicText.includes('第 2 步'));
  const audit = Audit.auditProof(JSON.parse(JSON.stringify(input)), result);
  assert.equal(audit.verified, true, audit.reason);
  assert.equal(audit.classification, 'verified-simple-candidate', audit.reason);
  assert.equal(audit.renderedCardCount, 1);
  assert.deepEqual(audit.cardMetric.cards.map(item => plain(item.title)),
    [plain(card.title)]);

  assert.throws(() => Cards.render(ctx, atom), /完整 trace/);
  const missingRead = structuredClone(checked.trace);
  missingRead.steps[0].reads.pop();
  assert.throws(() => Cards.render(ctx, missingRead), /读取记录/);
  const badAfter = structuredClone(checked.trace);
  badAfter.steps[0].after[ctx.target.cell] = 1 - ctx.target.value;
  assert.throws(() => Cards.render(ctx, badAfter), /步骤后的盘面与声明不符/);
  const hidden = structuredClone(checked.trace);
  const unexplained = structuredClone(atom);
  unexplained.index = hidden.steps.length;
  unexplained.step.op = 'count.fill';
  hidden.steps.push(unexplained);
  assert.throws(() => Cards.render(ctx, hidden), /没有对应的逐格解释/);
  return rendered;
}

function checkSingletonPromotions() {
  // These boards exercise presentation through the unchanged production entry.
  const examples = [
    {
      label: '两面相连旗和两个独立未知格',
      board: {
        rows: ['FF?', '?3.', '?.?'],
        p: true,
        clues: [{ cell: 4, value: 3 }],
        target: { cell: 5, value: 1 },
      },
      expected: [{ cell: 5, val: 1 }, { cell: 7, val: 1 }],
      fixedRuns: [[0, 1]],
    },
    {
      label: '单旗和三个独立未知格',
      board: {
        rows: ['F?.', '?4?', '.?.'],
        p: true,
        clues: [{ cell: 4, value: 4 }],
        target: { cell: 2, value: 1 },
      },
      expected: [{ cell: 2, val: 1 }, { cell: 6, val: 1 }, { cell: 8, val: 1 }],
      fixedRuns: [[0]],
    },
  ];
  return examples.map(example => {
    const ctx = context(example.board);
    const proof = publicProof(ctx, ctx.target);
    assert.deepEqual(proof.checked.trace.steps[0].step.claims.map(claim =>
      claim.prop.body), example.expected);
    const rendered = checkSingletonView(ctx, proof);
    assert.deepEqual(rendered.items[0].analysis.fixedRuns.map(run => run.cells),
      example.fixedRuns);
    return {
      label: example.label,
      op: proof.checked.trace.steps[0].step.op,
      cards: rendered.cards.length,
      text: rendered.text,
    };
  });
}

function checkFrozenAndBaseline() {
  const r3 = frozenRecord(4);
  assert.equal(r3.id, 'normal:P:5x5/[P]5x5-10-8092@r3');
  assert.deepEqual(Object.keys(r3.proverInput).sort(), ['N', 'evidence', 'p', 'rows', 'target']);
  assert.equal(sha256(JSON.stringify(r3.proverInput)),
    '437e356daa0fde862cd616f0bf00ebeece4f566944323a24ecdbea7243bc691c');
  assert.equal(sha256(JSON.stringify(r3.proverInput.evidence)),
    '1a4e0549282281eb194c21672720e3e2e32d2dc56f6ce353c105ee33edb80691');

  const r4 = frozenRecord(5);
  assert.equal(r4.id, 'normal:P:5x5/[P]5x5-10-8092@r4');
  const r4Ctx = context(boardFromInput(r4.proverInput));
  const r4Proof = publicProof(r4Ctx, r4Ctx.target);
  assert.deepEqual(r4Proof.checked.trace.steps[0].step.claims.map(c => c.prop.body),
    [{ cell: 24, val: 1 }]);
  const r4Rendered = checkSingletonView(r4Ctx, r4Proof);
  assert.equal(r4Rendered.cards.length, 1);
  assert.equal(r4Rendered.items[0].analysis.arcs.some(arc => arc.mixed), false,
    'r4 仍走现有无旗未知弧分支');
  const r4Audit = Audit.auditProof(JSON.parse(JSON.stringify(r4Proof.input)), r4Proof.result);
  assert.equal(r4Audit.verified, true, r4Audit.reason);
  assert.equal(r4Audit.classification, 'verified-simple-candidate', r4Audit.reason);
  assert.equal(r4Audit.renderedCardCount, 1);

  if (fs.existsSync(PARENT_BASELINE)) {
    const report = JSON.parse(fs.readFileSync(PARENT_BASELINE, 'utf8'));
    const baselineR3 = report.records.find(record => record.id === r3.id);
    const baselineR4 = report.records.find(record => record.id === r4.id);
    assert.equal(baselineR3?.result?.ok, false);
    assert.equal(baselineR4?.result?.ok, true);
    assert.equal(baselineR4?.audit?.renderedCardCount, 2);
    assert.equal(baselineR4?.audit?.classification, 'verified-simple-candidate');
  }
  return { r3, r4, r4Proof, r4Rendered };
}

function checkExistingRepresentatives() {
  const names = [
    'p5-8092-r1',
    'p5-8092-r2-next',
    'p5-8092-r2-next-promoted-parity',
  ];
  for (const name of names) {
    const fixture = require('./' + name);
    const ctx = context(fixture.board);
    const proof = publicProof(ctx, ctx.target);
    const rendered = Cards.render(ctx, proof.checked.trace);
    assert.equal(rendered.cards.length, 2, name + ' 应继续生成两张卡');
    assert.equal(proof.checked.trace.steps[0].step.op, Saturation.OP);
  }
  return names;
}

function checkIndependentModels() {
  const original = frozenRecord(4).proverInput;
  const examples = [
    ['r3', original, 3],
    ['length-five', {
      N: 3, rows: ['?F?', '.4.', '.F.'], target: { cell: 8, value: 0 },
      evidence: [{ kind: 'clue', cell: 4, value: 4, p: true }], p: true,
    }, 4],
    ['length-seven', {
      N: 3, rows: ['?F.', '.4.', '.F.'], target: { cell: 8, value: 0 },
      evidence: [{ kind: 'clue', cell: 4, value: 4, p: true }], p: true,
    }, 4],
  ];
  const counts = {};
  for (const [label, input, reading] of examples) {
    const models = modelsForRing(ringStatuses(input), reading);
    assert(models.length > 0, label + ' 应至少有一个模型');
    const ctx = context(boardFromInput(input));
    const clue = input.evidence.find(item => item?.kind === 'clue');
    const info = Saturation.analyze(ctx,
      State.snapshot(State.createState(ctx, ctx.facts)),
      { cell: clue.cell, value: clue.value });
    const ring = Wall2.ring(ctx.N, clue.cell);
    for (const model of models) {
      for (const claim of info.claims) {
        const actualSlot = ring.indexOf(claim.cell);
        assert(actualSlot >= 0);
        assert.equal(model[actualSlot], claim.val);
      }
    }
    counts[label] = models.length;
  }
  return counts;
}

function main(args = []) {
  const frozen = checkFrozenAndBaseline();
  const singletonPromotions = checkSingletonPromotions();
  if (args.includes('--singleton-view')) {
    console.log(JSON.stringify({
      r4: frozen.r4Rendered.text,
      r4Cards: frozen.r4Rendered.cards.length,
      r4Op: frozen.r4Proof.checked.trace.steps[0].step.op,
      singletonPromotions,
    }, null, 2));
    console.log('PASS P 单格段一张结论卡、公共重放、完整读取链与多单格展示。');
    return;
  }
  const original = checkFixture(require('./p5-8092-r3-mixed'), '原盘 r3');
  const promoted = checkFixture(require('./p5-8092-r3-mixed-promoted'), '五格中间旗');
  const singleArc = checkFixture(require('./p5-8092-r3-mixed-single-arc'), '七格单混合弧');
  const multiple = checkFixture(require('./p5-8092-r3-mixed-multiple'), '两条混合段');
  checkClosedForm();
  checkBoundaries();
  checkCheckerRejections(frozen.r3.proverInput);
  checkIndependentModels();
  const representatives = checkExistingRepresentatives();
  console.log(JSON.stringify({
    frozenR3: '258d339 父基线 no-proof；当前无 options 一步找到并公共重放',
    frozenR4: '既有 r2 算子保持不变，一步一张结论卡 verified-simple-candidate',
    singletonPromotions,
    cards: {
      original: [plain(original.card1.title), plain(original.card2.title)],
      promoted: [plain(promoted.card1.title), plain(promoted.card2.title)],
      singleArc: [plain(singleArc.card1.title), plain(singleArc.card2.title)],
      multiple: [plain(multiple.card1.title), plain(multiple.card2.title)],
      r4: frozen.r4Rendered.cards.map(card => plain(card.title)),
    },
    closedFormFlagPatterns: checkClosedForm(),
    existingRepresentatives: representatives,
  }, null, 2));
  console.log('PASS P 混合段整段上限、闭式旗兼容、单弧去重、原推广公共重放、图卡与 r1/r2/r4 回归。');
}

module.exports = {
  context,
  publicInput,
  publicProof,
  find,
  checkFixture,
  checkClosedForm,
  checkBoundaries,
  checkFrozenAndBaseline,
  checkSingletonView,
  checkSingletonPromotions,
};

if (require.main === module) main(process.argv.slice(2));
