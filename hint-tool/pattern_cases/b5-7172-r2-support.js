'use strict';
// Acceptance support only. Each fixture invokes the public default
// P.proveHint once with no options, then verifies through P.verifyProof and
// renders the real replay trace through the independent line-fill view.
const assert = require('node:assert/strict');
const { performance } = require('node:perf_hooks');
const Core = require('../proof_core');
const Engine = require('../engine');
const P = require('../prover');
const Source = require('../proof_balance_count_source');
const View = require('../proof_balance_line_fill_view');
const Audit = require('../scan_proof_audit');

const BANNED = /名额|容量|份雷|计数扣减|联立|反证|分类|假设|枚举|坐标|undefined|NaN|\u0001|\u0002/;
const plain = value => String(value).replace(/<[^>]*>/g, '');

function assertInputEvidence(board) {
  assert.deepEqual(Object.keys(board).sort(),
    ['balance', 'clues', 'evidence', 'rows', 'target'].sort(),
    '样例盘面字段必须保持最小输入');
  assert.equal(board.balance, true, '样例必须显式开启 [B]');
  assert.equal(Object.prototype.hasOwnProperty.call(board, 'total'), false,
    '样例不能携带未授权的总雷数');
  assert(Array.isArray(board.evidence), '样例缺少精确 evidence');
  const balance = board.evidence.filter(item => item?.kind === 'balance');
  assert.equal(balance.length, 1, 'evidence 中应恰有一个 balance');
  assert.deepEqual(balance[0], { kind: 'balance' });
  const clues = board.evidence.filter(item => item?.kind === 'clue')
    .map(item => ({ cell: item.cell, value: item.value }));
  assert.deepEqual(clues, board.clues, '样例线索必须与 evidence 完全一致');
  assert(board.evidence.every(item =>
    item?.kind === 'clue' || item?.kind === 'balance'),
  '样例 evidence 只能包含授权线索和 balance');
  const N = board.rows.length;
  assert(Core.validRows(N, board.rows, false), '样例盘面编码无效');
  const facts = Array.from(Core.parseRows(N, board.rows, false));
  assert.equal(Core.clueEvidenceError(N, board.rows, facts, board.clues,
    false, false, false, false, false), null, '授权线索与盘面不符');
  assert(Core.validTarget(board.target, N * N), '样例目标无效');
  assert.equal(facts[board.target.cell], -1, '目标格必须未定');
}

function inputOf(board) {
  assertInputEvidence(board);
  return {
    N: board.rows.length,
    rows: board.rows.slice(),
    target: { ...board.target },
    evidence: structuredClone(board.evidence),
    balance: true,
  };
}

function possible(board, clues, opposite = false) {
  const N = board.rows.length;
  const evidence = [
    ...clues.map(clue => ({ kind: 'clue', cell: clue.cell, value: clue.value })),
    { kind: 'balance' },
  ];
  const encoded = Engine.encodeConstraints(N, evidence);
  const solver = new Engine.SatSolver();
  for (let variable = 0; variable < encoded.varCount; variable++) solver.newVar();
  for (const clause of encoded.enc.flat()) solver.addClause(clause);
  for (let cell = 0; cell < N * N; cell++) {
    const ch = board.rows[Math.floor(cell / N)][cell % N];
    if (ch === 'F') solver.addClause([cell + 1]);
    else if (ch === '?' || /^[0-8]$/.test(ch)) solver.addClause([-cell - 1]);
  }
  if (opposite)
    solver.addClause([board.target.value ? -board.target.cell - 1 : board.target.cell + 1]);
  return solver.ok && solver.solve();
}

function assertMathematicallyNecessary(board) {
  assert(possible(board, board.clues), '授权前提必须有完整 [B] 布局');
  assert.equal(possible(board, board.clues, true), false,
    '授权前提必须排除目标格取相反状态');
  for (const clue of board.clues) {
    const remaining = board.clues.filter(item => item.cell !== clue.cell);
    assert(possible(board, remaining, true),
      `删除线索 ${clue.cell} 后，目标格应能取相反状态`);
  }
}

function assertCards(fixture, board, checked, rendered) {
  assert.equal(rendered.cards.length, 1, '初等整线计数应并入排空卡');
  assert.deepEqual(rendered.cards.map(card => plain(card.title)), fixture.cardTitles);
  const [fillCard] = rendered.cards;
  const target = board.target.cell;
  const remainder = rendered.analysis.remainder;

  // No card may show the empty conclusion on an earlier state.
  assert.equal(fillCard.before[target], -1);
  assert.equal(fillCard.after[target], board.target.value);
  assert.deepEqual(Array.from(fillCard.after),
    Array.from(checked.trace.steps.at(-1).after));

  assert.equal(fillCard.opts.letters.get(target), 'A');
  for (const cell of remainder)
    assert(fillCard.references.singles.includes(cell) &&
      fillCard.opts.letters.has(cell), '空格必须带单格字母');
  assert.deepEqual(sorted(fillCard.references.clues),
    sorted(board.clues.map(clue => clue.cell)), '正文必须引用授权线索编号');
  for (const clue of fillCard.references.clues)
    assert(fillCard.opts.clueBadges.has(clue), '线索编号徽标缺失');

  for (const card of rendered.cards) {
    const byColor = new Map();
    for (const [cell, color] of card.opts.regionColors) {
      if (!byColor.has(color)) byColor.set(color, []);
      byColor.get(color).push(cell);
    }
    for (const group of card.references.groups) {
      if (group.length < 2) continue;
      assert(group.every(cell => card.opts.regionColors.has(cell)),
        '多格格组必须完整着色');
      for (const cell of group) {
        const color = card.opts.regionColors.get(cell);
        assert((byColor.get(color) || []).every(other => group.includes(other)),
          '同一色区不能截断或溢出当前格组');
      }
    }
    for (const content of [card.title, card.text]) {
      assert.doesNotMatch(plain(content), BANNED, '图卡含有抽象或禁用措辞');
    }
    assert(!/[?？]\s*$/.test(plain(card.title)), '标题必须直接写结论');
  }
  assert.match(rendered.html, /data-proof-number="1"/);
  assert.match(rendered.html, /class="pfig"/);
  assert.doesNotMatch(rendered.text, BANNED);
}

function extraUnusedLineStep(proof, checked) {
  const N = proof.N;
  const last = checked.trace.steps.at(-1);
  const args = {
    a: { kind: 'row', index: N - 2 },
    b: { kind: 'row', index: N - 1 },
  };
  const info = Source.analyze({ N, balance: true }, { st: Array.from(last.after) }, args);
  assert(info, '拒绝样例需要一条可重放的无关线差');
  const maxId = proof.root.steps.flatMap(step =>
    (step.claims || []).map(claim => claim.id)).reduce((a, b) => Math.max(a, b), 0);
  return {
    kind: 'operator',
    op: Source.OP,
    args,
    premises: [],
    claims: [{
      id: maxId + 1,
      prop: {
        theory: 'color-difference',
        body: {
          positive: info.positive.slice(),
          negative: info.negative.slice(),
          side: 'exact',
          value: info.value,
        },
      },
    }],
    children: [],
  };
}

function sorted(values) {
  return values.slice().sort((a, b) => a - b);
}

function checkSample(name, fixture) {
  const board = fixture.board;
  assertInputEvidence(board);
  assertMathematicallyNecessary(board);

  const started = performance.now();
  const found = P.proveHint(inputOf(board));
  const searchMs = Math.round(performance.now() - started);
  assert(found.ok, `${name}: 默认 P.proveHint 失败：${found.error}`);
  const proof = found.proof;
  const checked = P.verifyProof(proof);
  assert(checked.ok, checked.errors.join('；'));
  const trace = checked.trace;
  assert.equal(proof.mode, 'direct');
  assert.equal(proof.root.direct, true);
  assert(!trace.assumptions.length && trace.steps.every(entry => !entry.children.length));
  assert.equal(proof.balance, true);
  assert.equal(proof.total, null, '证明不得附加总雷数');
  assert.deepEqual(proof.clues, board.clues);
  assert.deepEqual(trace.steps.map(entry => entry.step.op), fixture.expectedOps);
  assert.equal(proof.root.steps.length, trace.steps.length);

  for (const entry of trace.steps) {
    assert(!entry.step.premises.some(ref => ref.kind === 'total'));
    for (const ref of entry.step.premises.filter(ref => ref.kind === 'clue')) {
      assert(board.evidence.some(item => item.kind === 'clue' &&
        item.cell === ref.cell &&
        (ref.value === undefined || item.value === ref.value)),
      '证明引用了未授权的线索');
    }
  }

  assert(!P.verifyProof({ ...proof, balance: false }).ok,
    '移除 [B] 后，旧证书必须被公共校验拒绝');
  for (const clue of board.clues) {
    const reduced = {
      ...proof,
      clues: proof.clues.filter(item => item.cell !== clue.cell),
    };
    assert(!P.verifyProof(reduced).ok,
      `移除线索 ${clue.cell} 后，旧证书必须被公共校验拒绝`);
  }

  const rendered = View.render(proof, trace);
  assert(rendered, `${name}: 新整线排空视图未识别默认证明`);
  assert(P.renderProofText(proof).includes(rendered.text), '公共文本必须采用整线排空视图');
  const publicHtml = P.renderProofHtml(proof);
  assert(publicHtml.includes('b-line-fill-empty') && !publicHtml.includes('b-line-fill-counts'),
    '公共图卡必须采用一张整线排空卡');
  const audit = Audit.auditProof(inputOf(board), found);
  assert.equal(audit.classification, 'verified-simple-candidate', audit.reason);
  assert.equal(audit.renderedCardCount, 1, '必须按实际呈现统计一张卡');
  assertCards(fixture, board, checked, rendered);

  // Appending a valid but unused step must make the view return null rather
  // than silently skipping an extra replayed step.
  const extraProof = structuredClone(proof);
  extraProof.root.steps.push(extraUnusedLineStep(proof, checked));
  const extraChecked = P.verifyProof(extraProof);
  assert(extraChecked.ok, '无关线差步骤本身应能公共重放：' + extraChecked.errors.join('；'));
  assert.equal(View.render(extraProof, extraChecked.trace), null,
    '无关步骤不在图卡依赖中时，视图必须返回 null');

  console.log(`B-line-fill ${name}: ${trace.steps.length} steps; ` +
    `${searchMs} ms; public replay ok; 1 card; strict dependency ok`);
  return { proof, trace, checked, rendered, searchMs };
}

function find(ctx, initial, target, fixture, name = fixture.id) {
  assert(fixture, '必须显式传入带精确 evidence 的 fixture');
  if (ctx) {
    assert.deepEqual(ctx.rows, fixture.board.rows);
    assert.deepEqual(ctx.clues, fixture.board.clues);
    assert.deepEqual(ctx.target, fixture.board.target);
  }
  return checkSample(name, fixture).proof.root;
}

module.exports = {
  find,
  checkSample,
  inputOf,
  assertInputEvidence,
  assertMathematicallyNecessary,
};
