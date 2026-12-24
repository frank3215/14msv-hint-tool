'use strict';
// Acceptance support only. Discovery uses the unmodified public default API;
// this file supplies no registry, runtime, search service or proof steps.
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const Core = require('../proof_core');
const P = require('../prover');
const State = require('../proof_state');
const Engine = require('../engine');
const Difference = require('../proof_color_difference');
const Source = require('../proof_balance_count_source');
const View = require('../proof_balance_count_view');
const DATA_DIR = process.env.HINT_B_DATA_DIR ||
  path.resolve(__dirname, '..', '..', '..', '14msv-proof-scan-data');
const DEFAULT_HTML = path.join(DATA_DIR, 'b-balance-readable.html');
const BANNED_TEXT = /名额|容量|份雷|计数扣减|联立|反证|分类|假设|枚举|undefined|NaN|\u0001|\u0002/;
const plainHtml = value => String(value).replace(/<[^>]*>/g, '');
const escapeHtml = value => String(value).replace(/[&<>"]/g, ch =>
  ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;' })[ch]);
const results = [];
let downloadedLines;
let atomsChecked = false;

function context(board) {
  const N = board.rows.length;
  assert(Core.validRows(N, board.rows), '样例盘面编码无效');
  const facts = Array.from(Core.parseRows(N, board.rows));
  const clues = structuredClone(board.clues || []);
  assert(Core.validTarget(board.target, N * N), '样例目标无效');
  assert.equal(facts[board.target.cell], -1, '目标格必须是未知格');
  assert.equal(Core.clueEvidenceError(N, board.rows, facts, clues,
    false, false, false, false, false, {}), null, '授权线索与盘面不符');
  return {
    N,
    n: N * N,
    rows: board.rows.slice(),
    clues,
    facts,
    adj: Core.buildAdj(N),
    balance: board.balance === true,
    total: board.total ?? null,
    target: { ...board.target },
    version: 2,
  };
}

function assertInputEvidence(board) {
  assert.equal(board.balance, true, '样例必须显式开启 [B]');
  assert.equal(Object.prototype.hasOwnProperty.call(board, 'total'), false,
    '样例不能携带未授权的总雷数证据');
  assert(Array.isArray(board.evidence), '样例缺少精确 evidence');
  const balances = board.evidence.filter(evidence => evidence?.kind === 'balance');
  assert.equal(balances.length, 1, 'evidence 中应恰有一个 balance');
  assert.deepEqual(balances[0], { kind: 'balance' });
  const clues = board.evidence.filter(evidence => evidence?.kind === 'clue')
    .map(evidence => ({ cell: evidence.cell, value: evidence.value }));
  assert.deepEqual(clues, board.clues, '样例线索必须与 evidence 完全一致');
  assert(board.evidence.every(evidence =>
    evidence?.kind === 'clue' || evidence?.kind === 'balance'),
  '样例 evidence 只能包含授权线索和 balance');
}

function readDownloadedTruth(fixture) {
  const file = path.join(DATA_DIR, 'all_puzzles_dedup.txt');
  assert(fs.existsSync(file), '缺少已下载的 all_puzzles_dedup.txt：' + file);
  const lines = downloadedLines ||= fs.readFileSync(file, 'utf8').split(/\r?\n/);
  const line = lines[fixture.source.line - 1];
  assert(line?.startsWith(fixture.source.label + '\t'),
    `${fixture.source.label} 与下载数据第 ${fixture.source.line} 行不符`);
  const code = line.split('\t')[1];
  const N = fixture.board.rows.length, n = N * N;
  assert.equal(code.length, n, '下载真值编码长度与盘面不符');
  const mines = [...code].flatMap((ch, cell) => /^[fF]$/.test(ch) ? [cell] : []);
  assert.deepEqual(mines, fixture.fullMines,
    `${fixture.source.label} 的 fullMines 与下载数据不符`);

  const truth = Uint8Array.from({ length: n }, (_, cell) =>
    fixture.fullMines.includes(cell) ? 1 : 0);
  const adj = Core.buildAdj(N);
  const rowCounts = Array.from({ length: N }, (_, r) =>
    truth.slice(r * N, (r + 1) * N).reduce((sum, value) => sum + value, 0));
  const colCounts = Array.from({ length: N }, (_, c) =>
    Array.from({ length: N }, (_, r) => truth[r * N + c])
      .reduce((sum, value) => sum + value, 0));
  assert(rowCounts.every(count => count === rowCounts[0]) &&
    colCounts.every(count => count === rowCounts[0]),
  '下载真值不满足每行每列同雷数');
  assert.equal(truth[fixture.board.target.cell], fixture.board.target.value,
    '下载真值与 #1 目标雷空不符');
  for (let cell = 0; cell < n; cell++) {
    const ch = fixture.board.rows[Math.floor(cell / N)][cell % N];
    const nearby = adj[cell].reduce((sum, other) => sum + truth[other], 0);
    if (/^[0-8]$/.test(ch)) {
      assert.equal(truth[cell], 0, '已翻开数字格不能是雷');
      assert.equal(nearby, Number(ch), `下载真值与盘面数字格 ${cell} 不符`);
    } else if (ch === 'F') {
      assert.equal(truth[cell], 1, '盘面旗必须对应下载真值中的雷');
    } else if (ch === '?') {
      assert.equal(truth[cell], 0, '已知空格不能是雷');
    }
  }
  for (const clue of fixture.board.clues) {
    assert.equal(truth[clue.cell], 0);
    assert.equal(adj[clue.cell].reduce((sum, other) => sum + truth[other], 0),
      clue.value, `授权线索 ${clue.cell} 与下载真值不符`);
  }
  return { code, mines, truth, k: rowCounts[0] };
}

function assertSavedFirstB(fixture) {
  const file = path.join(DATA_DIR, 'pes-first-B.json');
  assert(fs.existsSync(file), '缺少外部 pes-first-B.json');
  const saved = JSON.parse(fs.readFileSync(file, 'utf8'));
  const input = saved.hintRecord?.proverInput;
  assert(input, 'pes-first-B.json 缺少 hintRecord.proverInput');
  assert.equal(saved.id, fixture.id);
  assert.equal(saved.letter, 'B');
  assert.equal(saved.round, 0);
  assert.equal(input.N, fixture.board.rows.length);
  assert.deepEqual(input.rows, fixture.board.rows);
  assert.deepEqual(input.target, fixture.board.target);
  assert.deepEqual(input.evidence, fixture.board.evidence);
  assert.equal(input.balance, true);
  assert.equal(Object.prototype.hasOwnProperty.call(input, 'total'), false);
  assert.equal(Object.prototype.hasOwnProperty.call(saved, 'total'), false);
  assert.deepEqual(saved.evidence, fixture.board.evidence);
}

// Exhaustively enumerate complete boards under the mathematical definition
// of [B]: one global k in 0..N, exactly k mines in every row and column, with
// the authorized clue readings and all known flags/safe cells respected.
function enumerateBalanceModels(N, known, clues, options = {}) {
  const n = N * N;
  assert.equal(known.length, n);
  assert(known.every(value => value === -1 || value === 0 || value === 1));
  const adj = Core.buildAdj(N);
  const clueChecks = clues.map(clue => {
    const cells = (adj[clue.cell] || []).slice().sort((a, b) => a - b);
    const rows = cells.map(cell => Math.floor(cell / N));
    return {
      ...clue,
      cells,
      lastRow: Math.max(Math.floor(clue.cell / N), ...rows),
    };
  });
  const result = { byK: {}, models: [] };
  const collect = options.collect === true;
  const targetCell = Number.isInteger(options.targetCell) ? options.targetCell : null;

  for (let k = 0; k <= N; k++) {
    const rowOptions = [];
    let possible = true;
    for (let row = 0; row < N; row++) {
      const available = [];
      let fixed = 0, fixedMask = 0;
      for (let col = 0; col < N; col++) {
        const value = known[row * N + col];
        if (value === 1) {
          fixed++;
          fixedMask |= 1 << col;
        }
        else if (value === -1) available.push(col);
      }
      const need = k - fixed;
      if (need < 0 || need > available.length) {
        possible = false;
        break;
      }
      const masks = [];
      function choose(pos, left, mask) {
        if (left === 0) {
          masks.push(mask);
          return;
        }
        if (available.length - pos < left) return;
        for (let i = pos; i <= available.length - left; i++)
          choose(i + 1, left - 1, mask | (1 << available[i]));
      }
      choose(0, need, fixedMask);
      rowOptions.push(masks);
    }
    if (!possible) continue;

    const columns = Array(N).fill(0);
    const masks = Array(N).fill(0);
    const summary = { count: 0, targets: [0, 0] };
    function cluesOK(row) {
      for (const clue of clueChecks) {
        if (clue.lastRow !== row) continue;
        let mines = 0;
        for (const cell of clue.cells) {
          const r = Math.floor(cell / N), c = cell % N;
          mines += (masks[r] >> c) & 1;
        }
        if (mines !== clue.value) return false;
      }
      return true;
    }
    function visit(row) {
      if (row === N) {
        if (!columns.every(count => count === k)) return;
        summary.count++;
        if (targetCell != null) {
          const r = Math.floor(targetCell / N), c = targetCell % N;
          summary.targets[(masks[r] >> c) & 1]++;
        }
        if (collect) {
          const cells = new Uint8Array(n);
          for (let r = 0; r < N; r++)
            for (let c = 0; c < N; c++) cells[r * N + c] = (masks[r] >> c) & 1;
          result.models.push({ k, cells });
        }
        return;
      }
      for (const mask of rowOptions[row]) {
        let ok = true;
        for (let col = 0; col < N; col++) {
          if ((mask >> col) & 1 && columns[col] >= k) {
            ok = false;
            break;
          }
        }
        if (!ok) continue;
        for (let col = 0; col < N; col++) if ((mask >> col) & 1) columns[col]++;
        masks[row] = mask;
        if (cluesOK(row)) visit(row + 1);
        masks[row] = 0;
        for (let col = 0; col < N; col++) if ((mask >> col) & 1) columns[col]--;
      }
    }
    visit(0);
    if (summary.count) result.byK[k] = summary;
  }
  return result;
}

const countInModel = (grid, cells) =>
  cells.reduce((sum, cell) => sum + grid[cell], 0);
const differenceInModel = (grid, body) =>
  countInModel(grid, body.positive) - countInModel(grid, body.negative);

function assertClaimOnModels(prop, models) {
  const body = prop.body;
  for (const model of models) {
    const grid = model.cells;
    if (prop.theory === 'count') {
      const value = countInModel(grid, body.cells);
      if (body.side === 'exact') assert.equal(value, body.value);
      else if (body.side === 'min') assert(value >= body.value);
      else assert(value <= body.value);
    } else if (prop.theory === 'color-difference') {
      const value = differenceInModel(grid, body);
      if (body.side === 'exact') assert.equal(value, body.value);
      else if (body.side === 'min') assert(value >= body.value);
      else assert(value <= body.value);
    } else if (prop.theory === 'bool') {
      assert.equal(grid[body.cell], body.val);
    } else if (prop.theory === 'implication') {
      if (grid[body.when.cell] === body.when.val)
        assert.equal(grid[body.then.cell], body.then.val);
    } else {
      assert.fail('未知证明命题理论：' + prop.theory);
    }
  }
}

function assertSmallBoardMath() {
  const N = 3, known = Array(9).fill(-1);
  const all = enumerateBalanceModels(N, known, [], { collect: true });
  assert.deepEqual([0, 1, 2, 3].map(k => all.byK[k]?.count || 0), [1, 6, 6, 1]);
  assert.equal(all.models.length, 14);
  for (const model of all.models) {
    for (let r = 0; r < N; r++) {
      let count = 0;
      for (let c = 0; c < N; c++) count += model.cells[r * N + c];
      assert.equal(count, model.k);
    }
    for (let c = 0; c < N; c++) {
      let count = 0;
      for (let r = 0; r < N; r++) count += model.cells[r * N + c];
      assert.equal(count, model.k);
    }
  }

  const adj = Core.buildAdj(N);
  const ctx = {
    N, n: 9, rows: ['...', '...', '...'], clues: [], facts: Array(9).fill(-1),
    adj, balance: true, total: null, target: { cell: 1, value: 1 }, version: 2,
  };
  const lines = [
    { kind: 'row', index: 0 }, { kind: 'row', index: 1 }, { kind: 'row', index: 2 },
    { kind: 'column', index: 0 }, { kind: 'column', index: 1 }, { kind: 'column', index: 2 },
  ];
  const checkPairs = (useCtx, state, models) => {
    for (let i = 0; i < lines.length; i++) {
      for (let j = i + 1; j < lines.length; j++) {
        const args = { a: lines[i], b: lines[j] };
        const info = Source.analyze(useCtx, state, args);
        if (!info) continue;
        for (const model of models) {
          assert.equal(differenceInModel(model.cells, info), info.value,
            '线差结论必须对每个数学 [B] 布局成立');
        }
        const prop = {
          theory: Difference.THEORY,
          body: {
            positive: info.positive.slice(), negative: info.negative.slice(),
            side: 'exact', value: info.value,
          },
        };
        const step = {
          kind: 'operator', op: Source.OP, args, premises: [], children: [],
          claims: [{ id: 1, prop }],
        };
        assert(Source.check(useCtx, state, { step, premises: [], claims: step.claims }));
      }
    }
  };
  const blank = { st: known.slice(), facts: [], scope: 'root', version: 2 };
  checkPairs(ctx, blank, all.models);

  const marked = Array(9).fill(-1);
  marked[0] = 0; marked[1] = 1; marked[4] = 0; marked[6] = 1;
  const markedModels = enumerateBalanceModels(N, marked, [], { collect: true }).models;
  assert(markedModels.length > 0);
  checkPairs(ctx, { st: marked, facts: [], scope: 'root', version: 2 }, markedModels);

  // A corner 2 in a 3x3 [B] board has one k=1 layout and one k=2 layout.
  // Both force cell 1 to be a mine, so a proof may use line comparisons
  // without ever fixing the common count k.
  const variableKnown = known.slice();
  variableKnown[0] = 0;
  const variable = enumerateBalanceModels(N, variableKnown, [{ cell: 0, value: 2 }],
    { collect: true, targetCell: 1 });
  assert.deepEqual(Object.keys(variable.byK).map(Number).sort(), [1, 2]);
  assert.deepEqual(variable.models.map(model => model.k).sort(), [1, 2]);
  assert(variable.models.every(model => model.cells[1] === 1));
  checkPairs({ ...ctx, clues: [{ cell: 0, value: 2 }] }, blank, variable.models);

  const pure = candidate => candidate.steps?.length === 1 && candidate.steps[0].op === Source.OP;
  const first = [...Source.generate(ctx, blank, { target: { cell: 1 } })].find(pure);
  const withTotal = [...Source.generate({ ...ctx, total: 6 }, blank,
    { target: { cell: 1 } })].find(pure);
  assert.deepEqual(first.steps[0].args, withTotal.steps[0].args);
  assert.deepEqual(first.steps[0].claims[0].prop, withTotal.steps[0].claims[0].prop,
    '非法固定 k 的总量不能改变 B 源原子');

  const watched = { ...ctx };
  Object.defineProperty(watched, 'total', {
    enumerable: true,
    get() { throw new Error('B 源原子读取了 total'); },
  });
  const guarded = [...Source.generate(watched, blank, { target: { cell: 1 } })].find(pure);
  assert(guarded, 'B 源原子不应访问 total');
  assert(Source.check(watched, blank, {
    step: guarded.steps[0], premises: [], claims: guarded.steps[0].claims,
  }));
}

function assertAtomRejects(ctx, state) {
  const args = { a: { kind: 'column', index: 0 }, b: { kind: 'row', index: 0 } };
  const info = Source.analyze(ctx, state, args);
  assert(info);
  const prop = {
    theory: Difference.THEORY,
    body: {
      positive: info.positive.slice(), negative: info.negative.slice(),
      side: 'exact', value: info.value,
    },
  };
  const step = {
    kind: 'operator', op: Source.OP, args, premises: [], children: [],
    claims: [{ id: 1, prop }],
  };
  assert(Source.check(ctx, state, { step, premises: [], claims: step.claims }));

  const invalidArgs = [
    { a: { kind: 'row', index: 0 }, b: { kind: 'row', index: 0 } },
    { a: { kind: 'column', index: 1 }, b: { kind: 'column', index: 1 } },
    { a: { kind: 'row', index: -1 }, b: { kind: 'column', index: 0 } },
    { a: { kind: 'row', index: ctx.N }, b: { kind: 'column', index: 0 } },
    { a: { kind: 'diagonal', index: 0 }, b: { kind: 'column', index: 0 } },
    { a: { kind: 'row', index: 0, extra: true }, b: { kind: 'column', index: 0 } },
    { a: { kind: 'row', index: 0 }, b: { kind: 'column', index: 0 }, extra: true },
    {},
  ];
  for (const bad of invalidArgs) assert.equal(Source.analyze(ctx, state, bad), null);

  for (const flag of Source.MIXED_FLAGS) {
    const mixed = { ...ctx, [flag]: true };
    assert.equal(Source.guard(mixed), false, `guard 应拒绝 ${flag}`);
    assert.equal(Source.analyze(mixed, state, args), null);
    assert.equal([...Source.generate(mixed, state, {})].length, 0);
  }
  for (const missing of [{ ...ctx, balance: false }, { ...ctx, balance: 1 }, (() => {
    const out = { ...ctx };
    delete out.balance;
    return out;
  })()]) {
    assert.equal(Source.guard(missing), false);
    assert.equal(Source.analyze(missing, state, args), null);
    assert.equal(Source.check(missing, state, { step, premises: [], claims: step.claims }), false);
  }

  const changedClaim = mutate => {
    const next = structuredClone(step);
    mutate(next, next.claims[0].prop);
    return Source.check(ctx, state, {
      step: next, premises: next.premises, claims: next.claims,
    });
  };
  assert.equal(changedClaim(next => { next.args = { a: { kind: 'row', index: 1 }, b: { kind: 'row', index: 0 } }; }), false);
  assert.equal(changedClaim(next => { next.op = 'n.color-balance'; }), false);
  assert.equal(changedClaim(next => { next.premises = [{ kind: 'clue', cell: 10, value: 2 }]; }), false);
  assert.equal(changedClaim(next => { next.claims.push(structuredClone(next.claims[0])); }), false);
  assert.equal(changedClaim((next, claim) => { claim.body.value++; }), false);
  assert.equal(changedClaim((next, claim) => { claim.body.side = 'max'; }), false);
  assert.equal(changedClaim((next, claim) => { claim.body.positive.push(4); }), false);
  assert.equal(changedClaim((next, claim) => {
    [claim.body.positive, claim.body.negative] = [claim.body.negative, claim.body.positive];
  }), false);
  assert.equal(changedClaim((next, claim) => { claim.theory = 'count'; }), false);

  const safeState = structuredClone(state);
  safeState.st[info.positive[0]] = 0;
  assert.equal(Source.check(ctx, safeState, { step, premises: [], claims: step.claims }), false);
  const flagState = structuredClone(state);
  flagState.st[info.positive[0]] = 1;
  assert.equal(Source.check(ctx, flagState, { step, premises: [], claims: step.claims }), false);
}

function assertAuxIsolation(trace) {
  let last = 0;
  const ids = new Set();
  for (const entry of trace.steps) {
    assert.equal(entry.step.kind, 'operator');
    assert(!entry.children?.length);
    if (entry.step.op === Source.OP) {
      assert.equal(entry.step.premises.length, 0, 'B 线差不得依赖隐藏前提或辅助变量');
      assert.equal(entry.step.claims.length, 1);
    }
    const serialized = JSON.stringify(entry.step);
    assert(!/"(?:aux|auxiliary|variable|variables)"/i.test(serialized),
      '证明原子不得夹带每条线私有的辅助变量');
    for (const claim of entry.step.claims) {
      assert(claim.id > last, '共享分配器中的事实编号必须严格递增且不复用');
      last = claim.id;
      assert(!ids.has(claim.id));
      ids.add(claim.id);
    }
  }
}

function checkView(fixture, proof, trace, ctx) {
  const rendered = View.render(proof, trace);
  if (!rendered) return null;
  if (fixture.cardTitles) {
    assert.equal(rendered.cards.length, fixture.cardTitles.length);
    assert.deepEqual(rendered.cards.map(card => plainHtml(card.title)), fixture.cardTitles);
  }
  for (const [index, card] of rendered.cards.entries()) {
    const number = index + 1;
    if (card.opts.letters.has(ctx.target.cell))
      assert.equal(card.opts.letters.get(ctx.target.cell), 'A', '目标出现时必须固定为 A');
    const byColor = new Map();
    for (const [cell, color] of card.opts.regionColors)
      byColor.set(color, [...(byColor.get(color) || []), cell]);
    for (const group of card.references.groups) {
      if (group.length < 2) continue;
      assert(group.every(cell => card.opts.regionColors.has(cell)),
        `第${number}张卡的多格格组必须完整着色`);
      for (const cell of group) {
        const color = card.opts.regionColors.get(cell);
        assert((byColor.get(color) || []).every(other => group.includes(other)),
          `第${number}张卡的颜色必须按完整色区显示，不能截断同一色区`);
      }
    }
    for (const clue of card.references.clues)
      assert(proof.clues.some(authorized => authorized.cell === clue),
        '图卡引用了授权证据之外的线索');
    const plain = plainHtml(card.title) + '\n' + plainHtml(card.text);
    assert.doesNotMatch(plain, BANNED_TEXT, `第${number}张卡含有禁用措辞或坏值`);
    assert(!/[?？]\s*$/.test(plainHtml(card.title)), '标题必须直接写结论');
    assert.match(rendered.html, new RegExp(`data-proof-number="${number}"`));
  }
  assert.match(rendered.html, /class="pfig"/);
  assert.doesNotMatch(rendered.text, BANNED_TEXT);
  assert.doesNotMatch(plainHtml(rendered.html), BANNED_TEXT);
  return rendered;
}


// Only exact evidence enters discovery. In particular neither fixture truth
// nor ctx.total / visible-but-unauthorized readings are passed to proveHint.
function inputOf(board) {
  assertInputEvidence(board);
  return { N: board.rows.length, rows: board.rows.slice(),
    target: { ...board.target }, evidence: structuredClone(board.evidence),
    balance: board.balance };
}

function assertNecessaryCounts(ctx) {
  // Independent satisfiability checks validate the constructed 8x8 example.
  // These models never enter discovery, the certificate or its explanation.
  function possible(clues, opposite) {
    const evidence = [...clues.map(q => ({ kind: 'clue', ...q })), { kind: 'balance' }];
    const encoded = Engine.encodeConstraints(ctx.N, evidence);
    const solver = new Engine.SatSolver();
    for (let v = 0; v < encoded.varCount; v++) solver.newVar();
    encoded.enc.flat().forEach(clause => solver.addClause(clause));
    ctx.facts.forEach((value, cell) => {
      if (value !== -1) solver.addClause([value ? cell + 1 : -cell - 1]);
    });
    if (opposite) solver.addClause([ctx.target.value ? -ctx.target.cell - 1 : ctx.target.cell + 1]);
    return solver.ok && solver.solve();
  }
  assert(possible(ctx.clues, false), '全部授权前提必须有解');
  assert(!possible(ctx.clues, true), '授权前提必须排除目标的相反雷空');
  for (const clue of ctx.clues) {
    assert(possible(ctx.clues.filter(q => q !== clue), true),
      `线索 ${clue.cell} 必须参与推导；删除后应允许目标的相反雷空`);
  }
}

function checkSample(name, fixture, searchCtx, initial, target) {
  const board = fixture.board;
  assertInputEvidence(board);
  const ctx = context(board);
  if (searchCtx) {
    assert.deepEqual(searchCtx.rows, board.rows);
    assert.deepEqual(searchCtx.evidence, board.evidence);
    assert.deepEqual(searchCtx.clues, board.clues);
    assert.deepEqual(Array.from(initial), ctx.facts);
    assert.deepEqual(target, board.target);
  }
  let truth = null, math = null, modelCount = null;
  if (fixture.source?.line) {
    truth = readDownloadedTruth(fixture);
    if (fixture.savedFirstHint) assertSavedFirstB(fixture);
    math = enumerateBalanceModels(ctx.N, ctx.facts, ctx.clues,
      { collect: true, targetCell: ctx.target.cell });
    modelCount = math.models.length;
    assert(modelCount > 0, '授权前提必须有完整 B 布局');
    assert(math.models.every(model => model.cells[ctx.target.cell] === ctx.target.value));
    assert(math.models.some(model => model.cells.every((value, cell) => value === truth.truth[cell])),
      '下载真值应是授权数学布局之一');
    for (const clue of ctx.clues) {
      const reduced = enumerateBalanceModels(ctx.N, ctx.facts,
        ctx.clues.filter(q => q !== clue), { targetCell: ctx.target.cell });
      assert(Object.values(reduced.byK).some(group => group.targets[1 - ctx.target.value] > 0),
        `删除线索 ${clue.cell} 后应允许目标的相反雷空`);
    }
  } else if (fixture.necessaryCounts) {
    assertNecessaryCounts(ctx);
  }
  if (!atomsChecked) {
    assertSmallBoardMath();
    const atomState = State.snapshot(State.createState(ctx, ctx.facts, { scope: 'root', version: 2 }));
    assertAtomRejects(ctx, atomState);
    atomsChecked = true;
  }

  const started = performance.now();
  const found = P.proveHint(inputOf(board));
  const searchMs = Math.round(performance.now() - started);
  assert(found.ok, `${name}: 默认 P.proveHint 失败：${found.error}; ${JSON.stringify(found.stats)}`);
  const proof = found.proof;
  const checked = P.verifyProof(proof);
  assert(checked.ok, checked.errors.join('；'));
  const trace = checked.trace;
  assert.equal(proof.mode, 'direct');
  assert(proof.root.direct);
  assert(!trace.assumptions.length && trace.steps.every(entry => !entry.children.length));
  assert.equal(proof.balance, true);
  assert(proof.total == null, '证明不得附加总雷数');
  assert.deepEqual(proof.clues, board.clues);
  assert.deepEqual(trace.steps.map(entry => entry.step.op), fixture.expectedOps);
  assert.equal(proof.root.steps.length, trace.steps.length);
  assertAuxIsolation(trace);
  for (const entry of trace.steps) {
    assert(!entry.step.premises.some(ref => ref.kind === 'total'));
    for (const ref of entry.step.premises.filter(ref => ref.kind === 'clue')) {
      // Public combination atoms can identify a clue by cell alone; its
      // value is resolved from proof.clues, already checked against evidence.
      assert(board.evidence.some(e => e.kind === 'clue' && e.cell === ref.cell &&
        (ref.value === undefined || e.value === ref.value)),
        '证明引用了未授权线索');
    }
    if (math) for (const claim of entry.step.claims) assertClaimOnModels(claim.prop, math.models);
  }
  if (fixture.necessaryCounts) {
    const usedClues = new Set(trace.steps.flatMap(entry => entry.step.premises
      .filter(ref => ref.kind === 'clue').map(ref => ref.cell)));
    assert.deepEqual([...usedClues].sort((a, b) => a - b), board.clues.map(q => q.cell).sort((a, b) => a - b));
  }
  // Recheck the same public certificate after deleting necessary evidence;
  // no negative search and no customized replay runtime are used.
  for (const clue of board.clues) {
    const reduced = { ...proof, clues: proof.clues.filter(q => q.cell !== clue.cell) };
    assert(!P.verifyProof(reduced).ok, `删除线索 ${clue.cell} 后旧证书必须被拒绝`);
  }
  if (proof.root.steps.some(step => step.op === Source.OP)) {
    assert(!P.verifyProof({ ...proof, balance: false }).ok, '删除 B 后旧线差证书必须被拒绝');
  }
  if (fixture.otherDigits) {
    const changed = structuredClone(board);
    fixture.otherDigits(changed);
    assert.notDeepEqual(changed.rows, board.rows);
    assert.deepEqual(inputOf(changed).evidence, board.evidence);
    assert.deepEqual(Array.from(Core.parseRows(ctx.N, changed.rows)), ctx.facts);
    assert(P.verifyProof({ ...proof, rows: changed.rows }).ok,
      '改变未授权数字读数后，同一公共证书必须仍成立');
  }
  const rendered = checkView(fixture, proof, trace, ctx);
  const viewStatus = rendered ? 'rendered' : 'pending-view';
  const result = { name, fixture, ctx, truth, math, proof, trace, found, modelCount,
    steps: trace.steps.length, searchMs, rendered, viewStatus };
  results.push(result);
  exportHtml(results, DEFAULT_HTML);
  console.log(`B-default ${name}: ${result.steps} steps; ${searchMs} ms; public replay ok; ${viewStatus}`);
  return result;
}

function find(ctx, initial, target, fixture, name = fixture.id) {
  assert(fixture, '必须显式传入带精确 evidence 的 fixture');
  return checkSample(name, fixture, ctx, initial, target).proof.root;
}

function exportHtml(items, outputPath) {
  const app = fs.readFileSync(path.join(__dirname, '..', 'index.html'), 'utf8');
  const css = [...app.matchAll(/<style\b[^>]*>([\s\S]*?)<\/style>/g)].map(match => match[1]).join('\n');
  const sections = items.map(item => `<section class="b-sample">
<h2>${escapeHtml(item.fixture.source?.label || item.name)}</h2>
<p>默认 P.proveHint · ${item.steps} 个原子步骤 · 公共校验通过 · ${item.viewStatus}</p>
<p>授权 evidence：<code>${escapeHtml(JSON.stringify(item.fixture.board.evidence))}</code></p>
${item.rendered?.html || '<p>pending-view：默认证明已通过公共校验；当前 B view 尚未识别此链。</p>'}
</section>`).join('\n');
  const html = `<!doctype html><html lang="zh-CN" data-theme="dark"><meta charset="utf-8">
<title>B 默认首提示证明</title><style>${css}</style>
<style>.b-sample{margin:2rem 0;padding-top:1rem;border-top:1px solid #666}</style>
<body><main class="wrap" style="max-width:860px"><h1>B 默认首提示证明</h1>
<p>每个样例只调用一次不带 options 的 P.proveHint；图卡来自公共重放后的当前 B view。</p>
${sections}</main></body></html>`;
  fs.mkdirSync(path.dirname(outputPath), { recursive: true });
  fs.writeFileSync(outputPath, html);
  return outputPath;
}

module.exports = { find, checkSample, context, inputOf, assertInputEvidence,
  readDownloadedTruth, assertSavedFirstB, enumerateBalanceModels,
  assertSmallBoardMath, assertAtomRejects, assertAuxIsolation, DEFAULT_HTML };
