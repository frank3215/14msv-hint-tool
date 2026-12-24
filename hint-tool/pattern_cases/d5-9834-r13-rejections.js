'use strict';

/*
 * Rejection tests for the independent D5-9834 round-13 atoms and views.
 *
 * Every rejection keeps the preceding valid facts where possible and removes
 * or changes exactly one mathematical or structural premise. No shared module
 * is modified; all checks go through the independent registry or public
 * Cert.verifyProof.
 */
const assert = require('node:assert/strict');
const E = require('../engine');
const Core = require('../proof_core');
const State = require('../proof_state');
const Composition = require('../proof_composition');
const Exclusion = require('../proof_domino_partner_exclusion');
const ExclusionView = require('../proof_domino_partner_exclusion_view');
const Contact = require('../proof_domino_known_mine_contact');
const ContactView = require('../proof_domino_known_mine_contact_view');
const ChainView = require('../proof_domino_partner_exclusion_chain_view');
const DominoImplication = require('../proof_domino_implication');
const Recipes = require('../proof_domino_partner_exclusion_recipes');
const Support = require('./d5-9834-r13-support');
const ChainFixture = require('./d5-9834-r13-chain');

const { runtime } = Support;
const plain = value => String(value).replace(/<[^>]*>/g, '');

function verifyRejected(proof, label) {
  const checked = runtime.verifyProof(structuredClone(proof));
  assert.equal(checked.ok, false, label + ' 必须被公共重放拒绝');
  return checked.errors;
}

const opName = step => step?.op || step?.rule?.type;

// Replay the unchanged proof prefix through the same public inspector used by
// certificate checking. The following negative check starts from this state.
function replayPrefix(proof, checked, stopIndex, ctx = Support.makeContext(proof)) {
  let state = State.createState(ctx, ctx.facts, { scope: 'root', version: 2 });
  assert(state, '无法建立前缀公共重放状态');
  for (let index = 0; index < stopIndex; index++) {
    const step = structuredClone(checked.trace.steps[index].step);
    const effect = runtime.inspectOperator(ctx, state, step);
    assert(effect, `此前步骤 ${index} ${opName(step)} 必须仍成立`);
    const next = State.commitChecked(state, effect);
    assert(next, `此前步骤 ${index} ${opName(step)} 无法提交`);
    state = next;
  }
  return { ctx, state };
}

function assertMissingPremiseRejected(proof, op = Exclusion.OPERATOR) {
  const checked = runtime.verifyProof(structuredClone(proof));
  assert.equal(checked.ok, true, '待测证明本身必须先通过公共重放');
  assert.equal(checked.trace.steps.length, proof.root.steps.length,
    '拒绝测试只接受无分支的根步骤序列');
  const index = checked.trace.steps.findIndex(entry =>
    opName(entry.step) === op && entry.step.premises?.length === 1);
  assert(index >= 0, `证明中没有带单一已发布前提的 ${op} 步骤`);
  const { ctx, state } = replayPrefix(proof, checked, index);
  const step = checked.trace.steps[index].step;
  assert(runtime.inspectOperator(ctx, state, structuredClone(step)),
    `${op} 在移除前提前应由公共检查器接受`);
  const missing = structuredClone(step);
  missing.premises = [];
  assert.equal(runtime.inspectOperator(ctx, state, missing), null,
    `只移除 ${op} 的已发布前提后必须拒绝`);
  const badProof = structuredClone(proof);
  badProof.root.steps[index].premises = [];
  assert.equal(runtime.verifyProof(badProof).ok, false,
    `缺少 ${op} 关键前提的完整证明必须被公共重放拒绝`);
  return { op, index, prefixSteps: index, rejected: true };
}

function assertRemovedKnownMineContactRejected(proof, op = Contact.OPERATOR) {
  const checked = runtime.verifyProof(structuredClone(proof));
  assert.equal(checked.ok, true, '待测证明本身必须先通过公共重放');
  assert.equal(checked.trace.steps.length, proof.root.steps.length,
    '拒绝测试只接受无分支的根步骤序列');
  const base = Support.makeContext(proof);
  for (let index = 0; index < checked.trace.steps.length; index++) {
    const step = checked.trace.steps[index].step;
    if (opName(step) !== op) continue;
    const cells = step.claims?.[0]?.prop?.body?.cells;
    if (!Array.isArray(cells) || cells.length !== 2) continue;
    const mines = [...new Set(cells.flatMap(cell => E.orthNeighbors(base.N, cell)))]
      .filter(cell => !cells.includes(cell) && base.facts[cell] === 1)
      .sort((a, b) => a - b);
    for (const mine of mines) {
      const ctx = { ...base, facts: base.facts.slice() };
      ctx.facts[mine] = 0;
      let state = State.createState(ctx, ctx.facts, { scope: 'root', version: 2 });
      let prefixHolds = !!state;
      for (let prior = 0; prior < index && prefixHolds; prior++) {
        const prefixStep = structuredClone(checked.trace.steps[prior].step);
        const effect = runtime.inspectOperator(ctx, state, prefixStep);
        const next = effect ? State.commitChecked(state, effect) : null;
        if (!next) prefixHolds = false;
        else state = next;
      }
      if (!prefixHolds) continue;
      if (runtime.inspectOperator(ctx, state, structuredClone(step))) continue;

      const badProof = structuredClone(proof);
      const row = Math.floor(mine / badProof.N), column = mine % badProof.N;
      assert.equal(badProof.rows[row][column], 'F',
        `格 ${mine} 在原证盘中必须是已知雷，才能只移除这项事实`);
      const chars = badProof.rows[row].split('');
      chars[column] = '?';
      badProof.rows[row] = chars.join('');
      badProof.facts = Array.from(Core.parseRows(badProof.N, badProof.rows));
      assert.equal(runtime.verifyProof(badProof).ok, false,
        `移除关键已知雷 ${mine} 的完整证明必须被公共重放拒绝`);
      return { op, index, mine, prefixSteps: index, rejected: true };
    }
  }
  assert.fail(`没有找到移除关键已知雷后此前步骤仍成立的 ${op} 孤立步骤`);
}

function directExclusion(state, ctx, options = {}) {
  const snap = options.snap || State.snapshot(state);
  const premiseRef = options.premiseRef || { kind: 'prop', scope: 'root', id: 4 };
  const stored = snap.facts.find(fact => fact.kind === 'prop' &&
    fact.scope === premiseRef.scope && fact.id === premiseRef.id);
  const prop = Object.prototype.hasOwnProperty.call(options, 'prop')
    ? options.prop : stored?.content;
  const claimProp = options.claimProp || {
    theory: 'count',
    body: { cells: options.cells || [19, 23], side: options.side || 'max',
      value: options.value === undefined ? 1 : options.value },
  };
  const claims = options.claims || [{ id: 99, prop: claimProp }];
  const stepPremises = options.stepPremises || [premiseRef];
  const premises = options.premises || stepPremises.map(ref => ({
    ref: structuredClone(ref), prop: structuredClone(prop), fact: null,
  }));
  const step = {
    kind: 'operator', op: options.op || Exclusion.OPERATOR,
    premises: structuredClone(stepPremises),
    args: options.args || {},
    claims: claims.map(claim => ({ id: claim.id, prop: structuredClone(claim.prop) })),
    children: options.children || [],
  };
  return Exclusion.check(options.ctx || ctx, snap, {
    step,
    claims: claims.map(claim => ({ id: claim.id, prop: structuredClone(claim.prop) })),
    premises,
  });
}

function directContact(ctx, snap, cells, options = {}) {
  const claimProp = options.claimProp || {
    theory: 'count',
    body: { cells: options.cells || cells, side: options.side || 'max',
      value: options.value === undefined ? 1 : options.value },
  };
  const claims = options.claims || [{ id: 99, prop: claimProp }];
  const premises = options.premises || [];
  const stepPremises = options.stepPremises || premises.map(item => item.ref);
  const step = {
    kind: 'operator', op: options.op || Contact.OPERATOR,
    premises: structuredClone(stepPremises),
    args: options.args || {},
    claims: claims.map(claim => ({ id: claim.id, prop: structuredClone(claim.prop) })),
    children: options.children || [],
  };
  return Contact.check(options.ctx || ctx, options.snap || snap, {
    step,
    claims: claims.map(claim => ({ id: claim.id, prop: structuredClone(claim.prop) })),
    premises,
  });
}

function checkExclusionMatrix(original) {
  const ctx = original.ctx;
  const premiseRef = original.refs.imp2324;
  const state = original.emitter.states[4];
  const snap = State.snapshot(state);
  const stored = snap.facts.find(fact => fact.id === premiseRef.id);
  assert.deepEqual(stored.content.body,
    { when: { cell: 23, val: 1 }, then: { cell: 24, val: 1 } });

  for (const cells of [[18, 23], [22, 23], [19, 23]])
    assert(directExclusion(state, ctx, { premiseRef, cells }),
      '两端其他正交邻格都应能推出至多一雷：' + cells.join(','));

  assert.equal(!!directExclusion(state, ctx, { premiseRef, cells: [19, 23], ctx: { ...ctx, domino: false } }),
    false, '移除 [D] 后排斥原子必须拒绝');

  const nonOrth = {
    st: snap.st.slice(), scope: 'root', version: 2,
    facts: [{
      kind: 'prop', scope: 'root', id: 1,
      content: { theory: 'implication', body: { when: { cell: 23, val: 1 }, then: { cell: 19, val: 1 } } },
    }],
  };
  assert.equal(!!directExclusion(null, ctx, {
    snap: nonOrth, premiseRef: { kind: 'prop', scope: 'root', id: 1 }, cells: [18, 23],
  }), false, 'X、Y 非正交时必须拒绝');

  for (const cells of [[1, 23], [23, 25], [19, 24], [19, 22]])
    assert.equal(!!directExclusion(state, ctx, { premiseRef, cells }), false,
      '非端点正交邻 Z 或缺少 X 的结论必须拒绝：' + cells.join(','));
  for (const options of [
    { cells: [19, 23], side: 'min' },
    { cells: [19, 23], value: 0 },
    { cells: [19, 23], value: 2 },
    { cells: [18, 19, 23] },
    { cells: [19, 19] },
  ]) assert.equal(!!directExclusion(state, ctx, { premiseRef, ...options }), false,
    '错误结论形式必须拒绝：' + JSON.stringify(options));

  const forged = structuredClone(stored.content);
  forged.body.then.cell = 25;
  assert.equal(!!directExclusion(state, ctx, { premiseRef, prop: forged }), false,
    '伪造已发表蕴含内容必须拒绝');
  assert.equal(!!directExclusion(state, ctx, {
    premiseRef: { kind: 'prop', scope: 'root', id: 99 }, cells: [19, 23],
  }), false, '不存在的 ref 必须拒绝');
  assert.equal(!!directExclusion(state, ctx, {
    premiseRef: { kind: 'prop', scope: 'root/child', id: premiseRef.id }, cells: [19, 23],
  }), false, '不可见 scope 的 ref 必须拒绝');
  assert.equal(!!directExclusion(state, ctx, {
    premiseRef, stepPremises: [original.refs.imp1419], cells: [19, 23],
  }), false, '步骤原文 ref 与解析前提不一致必须拒绝');

  assert.equal(!!directExclusion(state, ctx, { premiseRef, stepPremises: [], premises: [] }),
    false, '缺少前提必须拒绝');
  const resolved = { ref: structuredClone(premiseRef), prop: structuredClone(stored.content), fact: null };
  assert.equal(!!directExclusion(state, ctx, {
    premiseRef, stepPremises: [premiseRef, premiseRef], premises: [resolved, resolved],
  }), false, '多余前提必须拒绝');
  const claim = { id: 99, prop: { theory: 'count', body: { cells: [19, 23], side: 'max', value: 1 } } };
  assert.equal(!!directExclusion(state, ctx, { premiseRef, claims: [claim, claim] }),
    false, '多条结论必须拒绝');
  assert.equal(!!directExclusion(state, ctx, { premiseRef, args: { x: 1 } }),
    false, '多余 args 必须拒绝');
  assert.equal(!!directExclusion(state, ctx, { premiseRef, children: [{}] }),
    false, '非空 children 必须拒绝');
  assert.equal(!!directExclusion(state, ctx, { premiseRef, op: 'bool.apply' }),
    false, '错误算子名必须拒绝');
}

function checkContactMatrix(original) {
  const ctx = original.ctx;
  const state = State.createState(ctx, ctx.facts, { scope: 'root', version: 2 });
  const snap = State.snapshot(state);
  for (const cells of [[7, 12], [18, 23], [12, 7]])
    assert(directContact(ctx, snap, cells), '已知雷接触的相邻未知对应被接受：' + cells.join(','));

  assert.equal(!!directContact(ctx, snap, [7, 12], { ctx: { ...ctx, domino: false } }), false,
    '移除 [D] 后接触容量必须拒绝');
  assert.equal(!!directContact(ctx, snap, [20, 21]), false,
    '没有已知雷接触的相邻未知对必须拒绝');
  assert.equal(!!directContact(ctx, snap, [18, 24]), false,
    '非正交未知对必须拒绝');
  assert.equal(!!directContact(ctx, snap, [7, 8]), false,
    '端点已非未知时必须拒绝');
  for (const options of [
    { cells: [7, 12], side: 'min' },
    { cells: [7, 12], value: 0 },
    { cells: [7, 12], value: 2 },
    { cells: [7, 12, 14] },
    { cells: [7, 7] },
  ]) assert.equal(!!directContact(ctx, snap, [7, 12], options), false,
    '错误接触容量结论必须拒绝：' + JSON.stringify(options));
  const claim = { id: 99, prop: { theory: 'count', body: { cells: [7, 12], side: 'max', value: 1 } } };
  assert.equal(!!directContact(ctx, snap, [7, 12], { claims: [claim, claim] }), false,
    '接触容量多条结论必须拒绝');
  assert.equal(!!directContact(ctx, snap, [7, 12], {
    premises: [{ ref: { kind: 'prop', scope: 'root', id: 1 } }],
  }), false, '接触容量不得接受前提');
  assert.equal(!!directContact(ctx, snap, [7, 12], { args: { mine: 8 } }), false,
    '接触容量不得接受自报 witness args');
  assert.equal(!!directContact(ctx, snap, [7, 12], { children: [{}] }), false,
    '接触容量不得含子步骤');
  assert.equal(!!directContact(ctx, snap, [7, 12], { op: 'bool.apply' }), false,
    '接触容量错误算子名必须拒绝');
}

function checkOriginalRejections(original) {
  const proof = original.proof;
  const exclusionIndex = proof.root.steps.findIndex(step => step.op === Exclusion.OPERATOR);
  assert(exclusionIndex >= 0);

  const dominoOff = structuredClone(proof);
  dominoOff.domino = false;
  verifyRejected(dominoOff, '原盘移除 [D]');

  const wrongZ = structuredClone(proof);
  wrongZ.root.steps[exclusionIndex].claims[0].prop.body.cells = [1, 23];
  verifyRejected(wrongZ, '保留 [D] 但把排斥 Z 改成非端点正交邻');

  const swappedZ = structuredClone(proof);
  swappedZ.root.steps[exclusionIndex].claims[0].prop.body.cells = [18, 23];
  verifyRejected(swappedZ, '排斥结论换成另一个有效 Z 后，下游仍依赖原 Z=19');

  const wrongPremise = structuredClone(proof);
  wrongPremise.root.steps[exclusionIndex].premises[0] = structuredClone(original.refs.imp1419);
  verifyRejected(wrongPremise, '排斥步骤引用错误的蕴含');

  const extraPremise = structuredClone(proof);
  extraPremise.root.steps[exclusionIndex].premises.push(structuredClone(original.refs.imp2324));
  verifyRejected(extraPremise, '排斥步骤多一个前提');

  const clueThree = structuredClone(proof);
  clueThree.rows[2] = '02.3.';
  clueThree.clues[0].value = 3;
  clueThree.facts = Array.from(Core.parseRows(clueThree.N, clueThree.rows));
  verifyRejected(clueThree, '原盘把授权线索 13 从 4 改成 3');

  // The explicit anti-model keeps [D] and the board, changes only clue 13 to 3.
  const ctx = Support.makeContext(Support.ORIGINAL);
  const mines = new Set(Support.ORIGINAL.expect.alternativeTargetMineModel);
  const st = ctx.facts.slice();
  for (let cell = 0; cell < ctx.n; cell++) {
    if (ctx.facts[cell] === 1) assert(mines.has(cell), '反模型必须保留固定雷 ' + cell);
    if (ctx.facts[cell] === 0) assert(!mines.has(cell), '反模型不得把已知安全格设为雷 ' + cell);
    st[cell] = mines.has(cell) ? 1 : 0;
  }
  assert.equal(st[23], 1);
  for (const cell of mines)
    assert.equal(E.orthNeighbors(ctx.N, cell).filter(other => st[other] === 1).length, 1,
      '反模型中每颗雷必须恰有一个正交雷搭档：' + cell);
  assert.equal(ctx.adj[13].filter(cell => st[cell] === 1).length, 3,
    '反模型中线索 13 读数必须为 3');
  return { clueThreeErrors: verifyRejected(clueThree, '线索 13 改为 3'), antiModel: [...mines] };
}

function checkPromotedRejections(promoted) {
  const proof = promoted.proof;
  const exclusionIndex = proof.root.steps.findIndex(step => step.op === Exclusion.OPERATOR);
  assert(exclusionIndex >= 0);

  const dominoOff = structuredClone(proof);
  dominoOff.domino = false;
  verifyRejected(dominoOff, '推广证明移除 [D]');

  const wrongZ = structuredClone(proof);
  wrongZ.root.steps[exclusionIndex].claims[0].prop.body.cells = [7, 15];
  verifyRejected(wrongZ, '推广证明保留 [D] 但改排斥 Z 为非端点正交邻 15');

  const otherValidZ = structuredClone(proof);
  otherValidZ.root.steps[exclusionIndex].claims[0].prop.body.cells = [2, 7];
  verifyRejected(otherValidZ, '推广证明改成另一个数学有效的 Z=2 后，目标覆盖不再成立');

  // Keep all four clue sources and both valid comparisons, but change clue 21
  // from 1 to 2. The second difference becomes 26 - 8 = 1, so the counting
  // implication cannot be published.
  const altRows = Support.PROMOTED.board.rows.slice();
  altRows[3] = '.1?2??';
  const altClues = Support.PROMOTED.board.clues.map(clue =>
    clue.cell === 21 ? { ...clue, value: 2 } : { ...clue });
  const altCtx = Support.makeContext({
    board: { ...Support.PROMOTED.board, rows: altRows, clues: altClues },
  });
  const emitter = Support.createEmitter(altCtx);
  const altSources = altCtx.clues.map(clue => {
    const cells = altCtx.adj[clue.cell].filter(cell => altCtx.facts[cell] === -1)
      .sort((a, b) => a - b);
    return emitter.emit('count.source', [{ kind: 'clue', cell: clue.cell }],
      [Composition.count({ cells, side: 'exact', value: clue.value })]);
  });
  const altCmp1 = emitter.emit('count.compare', [altSources[0].ref, altSources[1].ref],
    [{ theory: 'color-difference', body: { positive: [7], negative: [26], side: 'exact', value: 0 } }],
    { signs: [1, -1] });
  const altCmp2 = emitter.emit('count.compare', [altSources[2].ref, altSources[3].ref],
    [{ theory: 'color-difference', body: { positive: [26], negative: [8], side: 'exact', value: 1 } }],
    { signs: [1, -1] });
  assert(altCmp1 && altCmp2, '改变线索 21 后四条来源与两次比较仍应先成立');
  assert.equal(emitter.steps.length, 6);
  const nextId = State.nextId(emitter.state, 'prop');
  const badDiff = {
    kind: 'operator', op: 'bool.difference-implication',
    premises: [structuredClone(altCmp2.ref)], args: {},
    claims: [{ id: nextId, prop: Composition.implies({ cell: 26, val: 1 }, { cell: 8, val: 1 }) }],
    children: [],
  };
  assert.equal(runtime.inspectOperator(altCtx, emitter.state, badDiff), null,
    '线索 21 从 1 改成 2 后，值非零的差分不得发布搭档蕴含');
  assert.equal(!!Exclusion.candidates(altCtx, State.snapshot(emitter.state))
    .some(item => item.pair && item.pair.x === 7 && item.pair.y === 8), false,
  '计数链缺掉 7=>8 后不得由新原子凭空得到搭档排斥前件');

  const mutatedProof = structuredClone(proof);
  mutatedProof.rows = altRows;
  mutatedProof.clues = altClues;
  mutatedProof.facts = Array.from(Core.parseRows(6, altRows));
  verifyRejected(mutatedProof, '推广盘线索 21 改成 2 后原证书必须失效');
  return { altClues: altClues.map(clue => ({ cell: clue.cell, value: clue.value })) };
}

function checkScopeRejections(scope) {
  const proof = scope.proof;
  assert.equal(proof.root.steps[9].op, 'cases');
  const noImport = structuredClone(proof);
  noImport.root.steps[9].children[0].imports = [];
  assert.match(verifyRejected(noImport, '子作用域不导入祖先蕴含')[0] || '', /引用|不成立|步骤1/);

  const wrongImport = structuredClone(proof);
  wrongImport.root.steps[9].children[0].imports = [{ kind: 'prop', scope: 'root', id: 10 }];
  verifyRejected(wrongImport, '子作用域只导入无关祖先事实仍引用 11');

  const wrongScopeRef = structuredClone(proof);
  wrongScopeRef.root.steps[9].children[0].steps[0].premises[0].scope = scope.childScopes[0];
  verifyRejected(wrongScopeRef, '子作用域把祖先 ref 伪造成当前 scope');

  const childState = State.forkState(scope.emitter.states[9],
    [{ kind: 'cell', cell: 18, val: 0 }],
    { scope: scope.childScopes[0], imports: [scope.trans.ref] });
  assert(childState);
  assert(directExclusion(childState, scope.ctx, {
    premiseRef: scope.trans.ref, cells: [1, 7],
  }), '子快照看见祖先事实时应接受');
  assert.equal(!!directExclusion(childState, scope.ctx, {
    premiseRef: { kind: 'prop', scope: scope.childScopes[0], id: scope.trans.ref.id }, cells: [1, 7],
  }), false, '子快照中把祖先事实伪装为当前 scope 必须拒绝');
  const noImportChild = State.forkState(scope.emitter.states[9],
    [{ kind: 'cell', cell: 18, val: 0 }],
    { scope: scope.childScopes[0], imports: [] });
  assert.equal(Exclusion.candidates(scope.ctx, State.snapshot(noImportChild)).length, 0,
    '未导入祖先事实时子作用域候选生成不得引用它');
  assert.equal([...Exclusion.generate(scope.ctx, State.snapshot(noImportChild),
    { type: 'goal', target: { cell: 1, value: 0 } })].length, 0,
  '未导入祖先事实时子作用域生成必须为空');
  return { childScope: scope.childScopes[0] };
}

function checkRecipeRejections() {
  // Removing [D] must stop the recipe before any step is proposed.
  const originalCtx = Support.makeContext(Support.ORIGINAL);
  const originalState = State.createState(originalCtx, originalCtx.facts,
    { scope: 'root', version: 2 });
  const noDomino = [...Recipes.generate({ ...originalCtx, domino: false },
    State.snapshot(originalState), { type: 'goal', target: { ...originalCtx.target } },
    { state: originalState })];
  assert.equal(noDomino.length, 0, '移除 [D] 后 recipe 必须停止生成');

  // Every one of the four promoted clues is indispensable to the counting
  // comparison route: dropping any one leaves no complete recipe candidate.
  for (let omit = 0; omit < Support.PROMOTED.board.clues.length; omit++) {
    const dropped = Support.PROMOTED.board.clues[omit].cell;
    const clues = Support.PROMOTED.board.clues
      .filter((_, index) => index !== omit).map(clue => ({ ...clue }));
    const ctx = Support.makeContext({
      board: { ...Support.PROMOTED.board, clues },
    });
    const state = State.createState(ctx, ctx.facts, { scope: 'root', version: 2 });
    const out = [...Recipes.generate(ctx, State.snapshot(state),
      { type: 'goal', target: { ...ctx.target } }, { state })];
    assert.equal(out.length, 0,
      '推广盘缺少授权线索 ' + dropped + ' 后 recipe 不得给出完整证明');
  }

  // Changing clue 21 from 1 to 2 keeps all four sources and two comparisons
  // valid, but destroys the zero difference into cell 7/8; the recipe must not
  // fabricate a partner relation or fall back to geometry.
  const altRows = Support.PROMOTED.board.rows.slice();
  altRows[3] = '.1?2??';
  const altClues = Support.PROMOTED.board.clues
    .map(clue => clue.cell === 21 ? { ...clue, value: 2 } : { ...clue });
  const altCtx = Support.makeContext({
    board: { ...Support.PROMOTED.board, rows: altRows, clues: altClues },
  });
  const altState = State.createState(altCtx, altCtx.facts, { scope: 'root', version: 2 });
  const alt = [...Recipes.generate(altCtx, State.snapshot(altState),
    { type: 'goal', target: { ...altCtx.target } }, { state: altState })];
  assert.equal(alt.length, 0,
    '线索 21 改成 2 后零差关系失效，recipe 不得给出完整证明');

  // Tampering with a compiled recipe sequence is rejected by both the public
  // preview and public certificate replay.
  const promotedCtx = Support.makeContext(Support.PROMOTED);
  const promotedState = State.createState(promotedCtx, promotedCtx.facts,
    { scope: 'root', version: 2 });
  const candidate = [...Recipes.generate(promotedCtx, State.snapshot(promotedState),
    { type: 'goal', target: { ...promotedCtx.target } }, { state: promotedState })][0];
  assert(candidate, '推广盘 recipe 必须给出基准候选');
  const badExclusion = structuredClone(candidate.steps);
  const exclusionStep = badExclusion.find(step => step.op === Exclusion.OPERATOR);
  exclusionStep.claims[0].prop.body.cells = [1, 15];
  assert.equal(Recipes.validateSequence(promotedCtx, State.snapshot(promotedState),
    badExclusion, { state: promotedState }).ok, false,
  '把排斥 Z 改成非端点正交邻后整序列预演必须拒绝');
  verifyRejected(Support.makeProof(promotedCtx, badExclusion),
    '把 recipe 排斥结论改成非端点 Z 后公共重放');
  const badPremise = structuredClone(candidate.steps);
  badPremise.find(step => step.op === Exclusion.OPERATOR).premises[0].id = 99;
  assert.equal(Recipes.validateSequence(promotedCtx, State.snapshot(promotedState),
    badPremise, { state: promotedState }).ok, false,
  '篡改 recipe 排斥前提引用后整序列预演必须拒绝');
  verifyRejected(Support.makeProof(promotedCtx, badPremise),
    '篡改 recipe 排斥前提引用后公共重放');

  // Ancestor reference guarantee: a child scope without the import rejects a
  // sequence citing the ancestor, even if a caller forges the visible snapshot.
  const core = Support.buildPromotedCore();
  const parentState = core.emitter.states[9];
  const trans = core.trans.ref;
  const childScope = 'root/step:9/case:0';
  const imported = State.forkState(parentState, [{ kind: 'cell', cell: 18, val: 0 }],
    { scope: childScope, imports: [trans] });
  const target = { cell: 1, value: 0 };
  const scoped = [...Recipes.generate(core.ctx, State.snapshot(imported),
    { type: 'goal', target }, { state: imported })][0];
  assert(scoped && scoped.steps.length === 2);
  assert.deepEqual(scoped.steps[0].premises, [trans]);
  assert.equal(scoped.steps[0].claims[0].id, 1);
  const noImport = State.forkState(parentState, [{ kind: 'cell', cell: 18, val: 0 }],
    { scope: childScope, imports: [] });
  assert(noImport);
  const realSnap = State.snapshot(noImport);
  assert.equal(realSnap.facts.some(fact => fact.scope === 'root' && fact.id === trans.id), false);
  const stored = State.snapshot(parentState).facts
    .find(fact => fact.kind === 'prop' && fact.scope === trans.scope && fact.id === trans.id);
  assert(stored, '祖先蕴含必须真实存在于父状态');
  const forgedSnap = {
    ...realSnap,
    facts: [...realSnap.facts, structuredClone(stored)],
  };
  const forgedWithRealState = Recipes.validateSequence(core.ctx, forgedSnap,
    structuredClone(scoped.steps), { state: noImport });
  assert.equal(forgedWithRealState.ok, false,
    '缺少祖先 import 时，即使快照被伪造，公共预演也必须拒绝');
  const forgedWithoutState = Recipes.validateSequence(core.ctx, forgedSnap,
    structuredClone(scoped.steps));
  assert.equal(forgedWithoutState.ok, false,
    '含已发表事实的快照没有真实 opaque state 时不得绕过公共预演');
  assert.match(forgedWithoutState.error || '', /state-required/);
  assert.equal(Recipes.validateSequence(core.ctx, State.snapshot(imported),
    structuredClone(scoped.steps), { state: imported }).ok, true,
  '真实导入祖先的子状态必须接受同一序列');
  return {
    noDomino: 'rejected', droppedClue: 'each of 4 rejected',
    changedClue21: 'rejected', tamperedSequence: 'rejected',
    forgedAncestorSnapshot: 'rejected without import state',
  };
}

function checkViewTampering(original, scope) {
  const exclusionEntry = original.checked.trace.steps.find(entry => entry.step.op === Exclusion.OPERATOR);
  const contactEntry = original.checked.trace.steps.find(entry => entry.step.op === Contact.OPERATOR);
  assert(exclusionEntry && contactEntry);
  assert(ExclusionView.renderStep(original.proof, exclusionEntry, {
    reference: () => '前置搭档结论',
  }), '真实排斥重放记录应可渲染');
  assert(ContactView.renderStep(original.proof, contactEntry), '真实接触重放记录应可渲染');

  const exclusionTamper = [
    ['after', entry => { entry.after[19] = 0; }],
    ['claim Z', entry => { entry.step.claims[0].prop.body.cells = [1, 23]; }],
    ['premise prop', entry => { entry.premises[0].prop.body.then.cell = 25; }],
    ['premise scope', entry => { entry.premises[0].ref.scope = 'fake'; }],
    ['premise id', entry => { entry.premises[0].ref.id = 99; }],
    ['step premise scope', entry => { entry.step.premises[0].scope = 'root/fake'; }],
    ['args', entry => { entry.step.args = { x: 1 }; }],
    ['extra premise', entry => { entry.step.premises.push(structuredClone(entry.step.premises[0])); }],
    ['before known cell', entry => { entry.before[0] = 0; }],
  ];
  for (const [label, mutate] of exclusionTamper) {
    const bad = structuredClone(exclusionEntry);
    mutate(bad);
    assert.throws(() => ExclusionView.renderStep(original.proof, bad, {
      reference: () => '前置搭档结论',
    }), '排斥视图必须拒绝篡改：' + label);
  }
  assert.throws(() => ExclusionView.renderStep({ ...original.proof, domino: false }, exclusionEntry, {
    reference: () => '前置搭档结论',
  }), '排斥视图必须拒绝非 [D] 证明');

  const contactTamper = [
    ['after', entry => { entry.after[7] = 0; }],
    ['claim cells', entry => { entry.step.claims[0].prop.body.cells = [1, 2]; }],
    ['claim value', entry => { entry.step.claims[0].prop.body.value = 2; }],
    ['args', entry => { entry.step.args = { mine: 8 }; }],
    ['premise', entry => {
      entry.step.premises = [{ kind: 'clue', cell: 13 }];
      entry.premises = [{ ref: entry.step.premises[0] }];
    }],
    ['before known mine', entry => { entry.before[8] = 0; }],
  ];
  for (const [label, mutate] of contactTamper) {
    const bad = structuredClone(contactEntry);
    mutate(bad);
    assert.throws(() => ContactView.renderStep(original.proof, bad),
      '接触视图必须拒绝篡改：' + label);
  }
  assert.throws(() => ContactView.renderStep({ ...original.proof, domino: false }, contactEntry),
    '接触视图必须拒绝非 [D] 证明');

  const childEntry = scope.checked.trace.steps[9].children[0].trace.steps
    .find(entry => entry.step.op === Exclusion.OPERATOR);
  assert(childEntry);
  const seen = [];
  const rendered = ExclusionView.renderStep(scope.proof, childEntry, {
    reference: ref => { seen.push(ref); return '前置搭档结论'; },
  });
  assert(rendered);
  assert.deepEqual(seen, [scope.trans.ref]);
  assert.deepEqual(rendered.analysis.premiseRef, scope.trans.ref);
}

function checkStrictChainView(original) {
  const rendered = ChainView.render(original.proof, original.checked.trace);
  assert(rendered, '真实 11 步证书应通过严格整链视图');
  assert.equal(rendered.cards.length, 5, '真实证书应压为 5 张严格整链卡');
  assert.deepEqual(rendered.cards.map(card => card.recordIndices), [
    [0, 1, 6], [3, 5, 8], [2, 7], [4, 9], [10],
  ], '整链卡必须按语义依赖分组');
  const covered = rendered.cards.flatMap(card => card.recordIndices).sort((a, b) => a - b);
  assert.deepEqual(covered, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10],
    '整链卡必须恰好覆盖全部重放步骤');
  assert(rendered.html.includes('proof-wiki.html#domino-known-mine-contact') &&
    rendered.html.includes('proof-wiki.html#domino-partner-exclusion'),
  '整链渲染必须带两个真实 Wiki 锚点');
  const titles = rendered.cards.map(card => plain(card.title).trim());
  for (const title of titles)
    assert(!/[?？]$/.test(title), '整链标题必须写结论：' + title);
  for (const card of rendered.cards) {
    const text = plain(card.title + ' ' + card.text);
    assert(!Support.BANNED_CARD_TEXT.test(text), '整链卡片只能使用雷空语言：' + text);
  }

  // Fragment traces and tampered replay records are rejected.
  assert.equal(ChainView.analyze(original.proof,
    original.checked.trace.steps.slice(0, -1)), null,
  '缺少末步的片段轨迹必须拒绝');
  assert.equal(ChainView.analyze(original.proof, original.checked.trace.steps), null,
  '只有步骤数组的片段必须拒绝');
  const badState = structuredClone(original.checked.trace);
  badState.steps[10].after[original.ctx.target.cell] = 1;
  assert.equal(ChainView.analyze(original.proof, badState), null,
  '篡改末步盘面状态的轨迹必须拒绝');
  const badPremise = structuredClone(original.checked.trace);
  badPremise.steps[5].step.premises[0].id = 5;
  badPremise.steps[5].premises[0].ref.id = 5;
  assert.equal(ChainView.analyze(original.proof, badPremise), null,
  '篡改排斥前提编号的轨迹必须拒绝');
  const badBranch = structuredClone(original.checked.trace);
  badBranch.steps[4].children = [{ scope: 'root/step:4/case:0' }];
  assert.equal(ChainView.analyze(original.proof, badBranch), null,
  '带子分支的轨迹必须拒绝');

  // Public-valid proof with an extra unrelated step is still rejected by the strict view.
  const extraProof = structuredClone(original.proof);
  extraProof.root.steps.splice(10, 0, {
    kind: 'operator', op: DominoImplication.OPERATOR, premises: [], args: {},
    claims: [{ id: 11, prop: DominoImplication.proposition(20, 21) }],
    children: [],
  });
  extraProof.root.steps[11].claims[0].id = 12;
  const extraChecked = Support.runtime.verifyProof(structuredClone(extraProof));
  assert.equal(extraChecked.ok, true,
    '多塞的无关搭档蕴含在盘面上本身有效，公共重放应接受');
  assert.equal(ChainView.render(extraProof, extraChecked.trace), null,
  '含未解释额外步骤的公共有效证明必须被严格整链拒绝');

  // Non-[D], refutation, import/assumption, and missing-middle-step variants.
  const nonDomino = structuredClone(original.proof);
  nonDomino.domino = false;
  assert.equal(ChainView.analyze(nonDomino), null, '非 [D] 证明必须拒绝');
  const refute = structuredClone(original.proof);
  refute.mode = 'refutation';
  assert.equal(ChainView.analyze(refute), null, '反设模式必须拒绝');
  const imported = structuredClone(original.proof);
  imported.root.imports = [{ kind: 'prop', scope: 'root', id: 99 }];
  assert.equal(ChainView.analyze(imported), null, '带导入的证明必须拒绝');
  const assumed = structuredClone(original.proof);
  assumed.root.assumptions = [{ kind: 'cell', cell: original.ctx.target.cell, val: 1 }];
  assert.equal(ChainView.analyze(assumed), null, '带根假设的证明必须拒绝');
  const missing = structuredClone(original.proof);
  missing.root.steps.splice(5, 1);
  assert.equal(Support.runtime.verifyProof(structuredClone(missing)).ok, false,
    '缺少排斥中间步的证明必须被公共重放拒绝');
  assert.equal(ChainView.analyze(missing), null, '缺少中间步的证明必须被严格整链拒绝');

  return {
    cards: rendered.cards.length,
    titles,
    rejected: [
      'fragment-steps', 'fragment-step-array', 'tampered-state', 'tampered-premise',
      'branch-trace', 'extra-public-valid-step', 'non-domino', 'refutation-mode',
      'imports', 'assumptions', 'missing-middle-step',
    ],
  };
}

function run() {
  const original = Support.buildOriginal();
  const core = Support.buildPromotedCore();
  const promoted = Support.finishPromoted(core);
  const scopeCore = Support.buildPromotedCore();
  const scope = Support.buildScopeProof(scopeCore);
  checkExclusionMatrix(original);
  checkContactMatrix(original);
  const originalRejections = checkOriginalRejections(original);
  const promotedRejections = checkPromotedRejections(promoted);
  const scopeRejections = checkScopeRejections(scope);
  const recipeRejections = checkRecipeRejections();
  checkViewTampering(original, scope);
  const chainView = checkStrictChainView(original);
  const promotedChainBuilt = ChainFixture.generatePromotedCount();
  const promotedChainView = {
    acceptance: ChainFixture.checkPromotedCountAcceptance(promotedChainBuilt),
    rejections: ChainFixture.checkPromotedCountStrictRejections(promotedChainBuilt),
  };
  return {
    exclusionChecker: 'domino / non-orth / bad-Z / both-ends / forged-premise / wrong-ref / multi-claim rejected',
    contactChecker: 'domino / no-contact / non-orth / forged-claim / premise rejected',
    originalRejections,
    promotedRejections,
    scopeRejections,
    recipeRejections,
    viewTampering: 'exclusion + contact + ancestor-scope cards verified; 17 tamper cases rejected',
    chainView,
    promotedChainView,
  };
}

module.exports = {
  run,
  assertMissingPremiseRejected,
  assertRemovedKnownMineContactRejected,
};

if (require.main === module) {
  const report = run();
  console.log('PASS rejections · 排斥与接触 checker、原盘/推广/scope/recipe 公共重放与视图篡改全部按预期拒绝或接受；原盘 5 卡与推广 5 卡 strict 整链各 17 项拒绝');
  console.log(JSON.stringify(report, null, 2));
}
