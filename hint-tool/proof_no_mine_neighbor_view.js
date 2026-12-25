/*
 * Reader cards for the [D]/[S] no-orthogonal-mine-neighbor theorem.
 *
 * Shared necessary condition:
 *   under [D] every mine has exactly one orthogonal mine neighbour;
 *   under [S] every mine has one or two orthogonal mine neighbours.
 * Therefore every mine has at least one orthogonal mine neighbour. If every
 * orthogonal neighbour of an unknown cell is already safe, that cell is safe.
 *
 * The theorem itself reads no clue or total. Complete-chain verification goes
 * through the public proof certificate, so a safe neighbour may come from an
 * ordinary clue or from another reader whose own checked step is present.
 * Rendering never silently drops a preceding step: every trace entry must be
 * assigned to a card that this view can explain.
 */
(function (root, factory) {
  if (typeof module === 'object' && module.exports)
    module.exports = factory(
      require('./engine.js'),
      require('./proof_core.js'),
      require('./proof_view.js'),
      require('./proof_certificate.js')
    );
  else
    root.HintProofNoMineNeighborView = factory(
      root.HintEngine,
      root.HintProofCore,
      root.HintProofView,
      root.HintProofCertificate
    );
})(typeof self !== 'undefined' ? self : this, function (Engine, Core, View, Certificate) {
  'use strict';

  const { UNK, SAFE, MINE } = Core;
  const LEGACY_RULE = 'domino-no-partner-safe';
  const OP = 'bool.domino-no-partner-safe';
  // These two spellings identify the same state-only theorem for display.
  // The public certificate still requires the registered operator to be valid.
  const NO_PARTNER_OPS = new Set([OP, LEGACY_RULE]);

  const fail = message => { throw new Error('无雷邻图卡：' + message); };
  const plain = value => !!value && typeof value === 'object' && !Array.isArray(value);
  const fields = (value, keys) => plain(value) &&
    Object.keys(value).every(key => keys.includes(key));
  const sorted = cells => Array.from(cells).sort((a, b) => a - b);

  function normalize(value) {
    if (value === null || typeof value !== 'object') return value;
    if (ArrayBuffer.isView(value)) return Array.from(value);
    if (Array.isArray(value)) return value.map(normalize);
    const out = {};
    for (const key of Object.keys(value).sort()) {
      if (value[key] === undefined) continue;
      out[key] = normalize(value[key]);
    }
    return out;
  }
  const stable = value => JSON.stringify(normalize(value));
  const same = (a, b) => stable(a) === stable(b);
  const valuesOf = value =>
    Array.isArray(value) || ArrayBuffer.isView(value) ? Array.from(value) : null;
  const validState = (value, n) => {
    const state = valuesOf(value);
    return !!state && state.length === n &&
      state.every(cell => cell === UNK || cell === SAFE || cell === MINE);
  };
  const sameState = (a, b) => {
    const left = valuesOf(a), right = valuesOf(b);
    return !!left && !!right && left.length === right.length &&
      left.every((value, index) => value === right[index]);
  };
  function sameCells(a, b) {
    return Array.isArray(a) && Array.isArray(b) &&
      a.length === b.length && a.every((cell, index) => cell === b[index]);
  }

  function boolBody(claim) {
    const prop = claim?.prop ?? claim;
    if (!plain(prop) || prop.theory !== 'bool' || !plain(prop.body) ||
        Object.keys(prop.body).some(key => key !== 'cell' && key !== 'val'))
      return null;
    const { cell, val } = prop.body;
    return Number.isSafeInteger(cell) && cell >= 0 && (val === SAFE || val === MINE)
      ? { cell, val } : null;
  }

  function conclusionsOf(step) {
    if (step?.kind === 'operator' && Array.isArray(step.claims)) {
      const out = step.claims.map(boolBody);
      return out.every(Boolean) ? out : null;
    }
    if (Array.isArray(step?.conclusions)) {
      const out = step.conclusions.map(item => plain(item) &&
        Number.isSafeInteger(item.cell) && (item.val === SAFE || item.val === MINE)
        ? { cell: item.cell, val: item.val } : null);
      return out.every(Boolean) ? out : null;
    }
    return [];
  }

  function stepName(step) {
    return step?.op || step?.rule?.type || '';
  }

  function handles(value) {
    if (typeof value === 'string') return NO_PARTNER_OPS.has(value);
    const step = value;
    if (!step || typeof step !== 'object') return false;
    if (step.kind === 'operator') return NO_PARTNER_OPS.has(step.op);
    return step.kind === 'derive' && step.rule?.type === LEGACY_RULE;
  }

  function proofContext(proof) {
    if (!proof || (proof.version !== 1 && proof.version !== 2))
      fail('只支持 v1 或 v2 的完整直接证明');
    const version = proof.version;
    const N = proof.N;
    if (!Number.isSafeInteger(N) || N < 1 ||
        !Array.isArray(proof.rows) || !Core.validRows(N, proof.rows, proof.wall === true))
      fail('盘面行无效');
    const n = N * N;
    if (!Core.validTarget(proof.target, n) || proof.target.value !== SAFE)
      fail('目标必须是有效的未知安全格');
    if (proof.snake !== true && proof.domino !== true)
      fail('证明没有启用 [S] 或 [D]');
    if (proof.mode !== undefined && proof.mode !== 'direct')
      fail('只接受直接证明');
    if (version === 2 && proof.mode !== 'direct')
      fail('v2 证明必须显式标为直接证明');
    const root = proof.root;
    if (!root || root.direct !== true || !Array.isArray(root.steps) || !root.steps.length)
      fail('根证明不是完整的直接步骤链');
    if (version === 2) {
      if (root.scope !== 'root' || !fields(root, ['scope', 'direct', 'imports', 'assumptions', 'steps', 'finish']) ||
          !Array.isArray(root.imports) || root.imports.length !== 0 ||
          !Array.isArray(root.assumptions) || root.assumptions.length !== 0 ||
          !plain(root.finish) || root.finish.type !== 'goal')
        fail('v2 根证明必须闭合在 root、无导入、无假设并以目标收尾');
    }
    const initial = Array.from(Core.parseRows(N, proof.rows, proof.wall === true));
    if (proof.facts !== undefined && !sameState(proof.facts, initial))
      fail('证书记载的盘面事实与 rows 不符');
    return {
      version, N, n, initial,
      rule: proof.snake === true ? 'snake' : 'domino',
      ctx: {
        ...proof, N, n, rows: proof.rows.slice(), facts: initial,
        adj: Core.buildAdj(N), snake: proof.snake === true,
        domino: proof.domino === true, version,
      },
    };
  }

  function suppliedTrace(trace) {
    if (trace === undefined || trace === null) return null;
    if (Array.isArray(trace)) return { kind: 'entries', value: trace };
    if (Array.isArray(trace.steps)) return { kind: 'trace', value: trace };
    if (trace.trace && Array.isArray(trace.trace.steps))
      return { kind: 'trace', value: trace.trace };
    fail('提供的 trace 必须是完整 trace 或完整步骤数组');
  }

  function checkNoNeighbor(info, proof, entry) {
    const step = entry.step;
    const before = valuesOf(entry.before), after = valuesOf(entry.after);
    const n = info.n;
    if (!validState(before, n) || !validState(after, n))
      fail('无雷邻步骤缺少有效的重放状态');
    if (!handles(step))
      fail('步骤不是无雷邻定理');
    if (step.kind === 'operator') {
      if (!Array.isArray(step.children) || step.children.length !== 0)
        fail('无雷邻算子不能包含分支');
      if (!fields(step.args || {}, ['target', 'neighbors', 'type']))
        fail('无雷邻算子参数无效');
    } else if (!plain(step.rule) || step.rule.type !== LEGACY_RULE) {
      fail('旧无雷邻步骤缺少 domino-no-partner-safe 规则');
    }
    const conclusions = conclusionsOf(step);
    if (!Array.isArray(conclusions) || conclusions.length !== 1 ||
        conclusions[0].val !== SAFE)
      fail('无雷邻步骤必须恰好把一格定为空');
    const target = conclusions[0].cell;
    if (!Number.isSafeInteger(target) || target < 0 || target >= n)
      fail('无雷邻目标格越界');
    const raw = step.kind === 'derive' ? step.rule : (step.args || {});
    if (raw.target !== undefined && raw.target !== target)
      fail('无雷邻目标与步骤声明不符');
    if (before[target] !== UNK || after[target] !== SAFE)
      fail('无雷邻目标格在步骤前必须未定、步骤后为空');
    const orth = sorted(Engine.orthNeighbors(info.N, target));
    if (!orth.length) fail('目标没有正交邻格');
    if (raw.neighbors !== undefined &&
        (!Array.isArray(raw.neighbors) || !sameCells(sorted(raw.neighbors), orth)))
      fail('无雷邻声明的正交邻格与盘面几何不符');
    if (!orth.every(cell => before[cell] === SAFE))
      fail('目标仍有未知或为雷的正交邻格');
    const expected = before.slice();
    expected[target] = SAFE;
    if (!sameState(after, expected))
      fail('无雷邻步骤还改变了其他格');
    if (entry.step.kind === 'operator' && Array.isArray(entry.premises) &&
        entry.premises.some(premise => !plain(premise)))
      fail('无雷邻步骤前提格式无效');
    return {
      kind: 'no-neighbor', op: stepName(step), rule: info.rule,
      target, neighbors: orth, before: before.slice(), after: after.slice(),
      conclusions: conclusions.map(item => ({ ...item })),
      scope: entry.scope || 'root',
    };
  }

  function clueOf(step) {
    const raw = step.kind === 'derive' ? step.rule :
      step.kind === 'operator' && step.op === 'bool.clue-unit' ? step.args : null;
    if (!plain(raw)) return null;
    const clue = raw.clue || (Number.isSafeInteger(raw.cell) && Number.isSafeInteger(raw.value)
      ? { cell: raw.cell, value: raw.value } : null);
    if (!plain(clue) || !Number.isSafeInteger(clue.cell) || !Number.isSafeInteger(clue.value))
      return null;
    return { cell: clue.cell, value: clue.value };
  }

  function checkClueUnit(info, proof, entry) {
    const step = entry.step;
    const before = valuesOf(entry.before), after = valuesOf(entry.after), n = info.n;
    if (!validState(before, n) || !validState(after, n))
      fail('线索前置步骤缺少有效的重放状态');
    const clue = clueOf(step);
    if (!clue) fail('前置线索步骤缺少线索读数');
    if (!Array.isArray(proof.clues) ||
        !proof.clues.some(item => item?.cell === clue.cell && item.value === clue.value))
      fail('前置线索步骤引用了未授权线索');
    const conclusions = conclusionsOf(step);
    if (!Array.isArray(conclusions) || !conclusions.length ||
        conclusions.some(item => item.val !== SAFE))
      fail('本视图只解释把未知邻格全部定为空的前置线索步骤');
    if (new Set(conclusions.map(item => item.cell)).size !== conclusions.length)
      fail('前置线索步骤重复列出同一格');
    const adj = info.ctx.adj[clue.cell];
    if (!Array.isArray(adj)) fail('线索邻域无效');
    const unknown = sorted(adj.filter(cell => before[cell] === UNK));
    const knownMines = adj.filter(cell => before[cell] === MINE).length;
    if (knownMines !== clue.value)
      fail('前置线索周围已知雷数与读数不符');
    if (!sameCells(sorted(conclusions.map(item => item.cell)), unknown))
      fail('前置线索结论没有覆盖全部尚未翻开的邻格');
    const expected = before.slice();
    for (const { cell, val } of conclusions) expected[cell] = val;
    if (!sameState(after, expected))
      fail('前置线索步骤改变了结论之外的格');
    return {
      kind: 'clue-unit', op: stepName(step), rule: info.rule,
      clue: { ...clue }, cells: unknown, knownMines,
      before: before.slice(), after: after.slice(),
      conclusions: conclusions.map(item => ({ ...item })),
      scope: entry.scope || 'root',
    };
  }

  function checkSnakeDegree(info, proof, entry) {
    const step = entry.step;
    if (info.rule !== 'snake' || step.kind !== 'operator' ||
        step.op !== 'bool.snake-degree-safe' || !fields(step.args || {}, ['mine']))
      return null;
    const before = valuesOf(entry.before), after = valuesOf(entry.after), n = info.n;
    if (!validState(before, n) || !validState(after, n))
      fail('[S] 雷邻前置步骤缺少有效的重放状态');
    const mine = step.args.mine;
    if (!Number.isSafeInteger(mine) || mine < 0 || mine >= n || before[mine] !== MINE)
      fail('[S] 雷邻前置步骤的依据格不是已知雷');
    const orth = sorted(Engine.orthNeighbors(info.N, mine));
    const partners = orth.filter(cell => before[cell] === MINE);
    if (partners.length !== 2)
      fail('[S] 雷邻前置步骤要求依据雷恰有两个正交雷邻');
    const unknown = sorted(orth.filter(cell => before[cell] === UNK));
    const conclusions = conclusionsOf(step);
    if (!Array.isArray(conclusions) || !conclusions.length ||
        conclusions.some(item => item.val !== SAFE) ||
        !sameCells(sorted(conclusions.map(item => item.cell)), unknown))
      fail('[S] 雷邻前置步骤没有覆盖其余未知正交邻格');
    const expected = before.slice();
    for (const { cell, val } of conclusions) expected[cell] = val;
    if (!sameState(after, expected))
      fail('[S] 雷邻前置步骤改变了结论之外的格');
    return {
      kind: 'snake-degree', op: step.op, rule: info.rule,
      mine, partners, cells: unknown, before: before.slice(), after: after.slice(),
      conclusions: conclusions.map(item => ({ ...item })), scope: entry.scope || 'root',
    };
  }

  function inspectStep(info, proof, entry) {
    if (handles(entry?.step)) return checkNoNeighbor(info, proof, entry);
    if (entry?.step?.kind === 'derive' && entry.step.rule?.type === 'clue-unit' ||
        entry?.step?.kind === 'operator' && entry.step.op === 'bool.clue-unit')
      return checkClueUnit(info, proof, entry);
    return checkSnakeDegree(info, proof, entry);
  }

  function inspectChain(proof, supplied) {
    const info = proofContext(proof);
    const checked = Certificate.verifyProof(structuredClone(proof));
    if (!checked.ok) fail('完整公共重放失败：' + checked.errors.join('；'));
    const trace = checked.trace;
    if (!trace || !Array.isArray(trace.steps)) fail('公共重放未返回完整步骤');
    const given = suppliedTrace(supplied);
    if (given) {
      const actual = given.kind === 'entries' ? trace.steps : trace;
      if (!same(given.value, actual))
        fail(given.kind === 'entries' ? '提供的步骤不是完整公共重放步骤' : '提供的 trace 不是完整公共重放 trace');
    }
    const full = { ...info, target: proof.target, rootSteps: proof.root.steps };
    if (!sameState(trace.before, info.initial))
      fail('公共 trace 起点与盘面事实不符');
    if (trace.target?.cell !== proof.target.cell || trace.target?.value !== proof.target.value)
      fail('公共 trace 目标与证明目标不符');
    const entries = trace.steps;
    let state = info.initial.slice();
    for (let index = 0; index < entries.length; index++) {
      const entry = entries[index], step = entry?.step;
      if (!plain(entry) || !step || !same(step, full.rootSteps[index]) ||
          entry.scope !== 'root' || entry.version !== info.version ||
          entry.index !== undefined && entry.index !== index ||
          (entry.children !== undefined &&
            (!Array.isArray(entry.children) || entry.children.length !== 0)))
        fail(`第 ${index + 1} 步与完整根 trace 不一一对应`);
      if (!validState(entry.before, info.n) || !sameState(entry.before, state) ||
          !validState(entry.after, info.n))
        fail(`第 ${index + 1} 步的重放前状态不连续`);
      const conclusions = conclusionsOf(step);
      if (!Array.isArray(conclusions)) fail(`第 ${index + 1} 步的结论格式无效`);
      const expected = state.slice();
      for (const { cell, val } of conclusions) {
        if (!Number.isSafeInteger(cell) || cell < 0 || cell >= info.n ||
            expected[cell] !== UNK && expected[cell] !== val)
          fail(`第 ${index + 1} 步的结论与当前状态冲突`);
        expected[cell] = val;
      }
      if (!sameState(entry.after, expected))
        fail(`第 ${index + 1} 步的重放后状态与结论不符`);
      state = expected;
    }
    if (!sameState(trace.after, state) ||
        state[proof.target.cell] !== proof.target.value)
      fail('整链结束状态没有推出目标');
    const used = Certificate.directGoalSteps(trace, proof.target);
    if (used.length !== entries.length)
      fail('完整 trace 含有不参与目标推导的额外步骤');
    const final = inspectStep(info, proof, entries[entries.length - 1]);
    if (!final || final.kind !== 'no-neighbor' || final.target !== proof.target.cell)
      fail('最后一步不是推出目标的完整无雷邻步骤');
    return { info, proof, checked, trace, entries, final };
  }

  function verify(proof, trace) {
    try {
      const checked = inspectChain(proof, trace);
      return { ok: true, errors: [], trace: checked.checked.trace, entries: checked.entries };
    } catch (error) {
      return { ok: false, errors: [String(error?.message || error)] };
    }
  }

  function inspect(proof, trace) {
    return inspectChain(proof, trace);
  }

  function names(api, cells) {
    return cells.map(cell => api.cell(cell)).join('、');
  }

  function noNeighborContent(api, proof, info) {
    const target = api.letter(info.target);
    const neighborNames = names(api, info.neighbors);
    const rule = info.rule === 'snake'
      ? `按${api.wiki('no-mine-neighbor', '[D]/[S] 每颗雷至少有一个正交雷邻')}，[S] 中每颗雷的上下左右必须紧挨着另一颗雷。`
      : `按${api.wiki('no-mine-neighbor', '[D]/[S] 每颗雷至少有一个正交雷邻')}，[D] 中每颗雷的上下左右必须有一个雷搭档。`;
    const lines = [
      rule,
      `${target}的上下左右邻格${neighborNames}都已知为空。`,
      info.rule === 'snake'
        ? `${target}的上下左右没有另一颗雷，所以${target}为空。`
        : `${target}找不到正交雷搭档，所以${target}为空。`,
    ];
    return { title: `${target}为空`, text: lines };
  }

  function clueUnitContent(api, proof, info) {
    const clue = api.clue(info.clue.cell);
    const name = info.cells.length === 1
      ? api.cell(info.cells[0]) : api.group(info.cells);
    const known = info.knownMines === 0
      ? `${clue}周围没有已知雷，读数是 ${info.clue.value}。`
      : `${clue}周围已经有 ${info.knownMines} 颗已知雷，读数正好是 ${info.clue.value}。`;
    const conclusion = info.cells.length === 1 ? `${name}为空` : `${name}全为空`;
    return {
      title: conclusion,
      text: [known, `它周围尚未翻开的格只有${name}，所以${conclusion}。`],
    };
  }

  function snakeDegreeContent(api, proof, info) {
    const mine = api.cell(info.mine);
    const partners = api.group(info.partners);
    const name = info.cells.length === 1
      ? api.cell(info.cells[0]) : api.group(info.cells);
    const conclusion = info.cells.length === 1 ? `${name}为空` : `${name}全为空`;
    return {
      title: conclusion,
      text: [
        `按${api.wiki('s-degree-safe', '两个雷邻旁的其余格为空')}，[S] 中每颗雷最多只能有两个正交雷邻。`,
        `${mine}是雷，${partners}是它的两个正交雷邻，所以${conclusion}。`,
      ],
    };
  }

  function assertCardShape(rendered, info) {
    if (!sameState(rendered.after, info.after))
      fail('图卡推得的雷空状态与重放后状态不符');
    if (info.kind === 'no-neighbor') {
      if (!rendered.opts.letters.has(info.target))
        fail('无雷邻目标没有单格字母');
      for (const cell of info.neighbors)
        if (!rendered.opts.letters.has(cell))
          fail('无雷邻图卡没有标出全部正交邻格');
    }
    if (info.kind === 'clue-unit') {
      if (!rendered.references.clues.includes(info.clue.cell) ||
          !rendered.opts.clueBadges.has(info.clue.cell))
        fail('线索前置图卡没有标出授权线索');
    }
  }

  function render(proof, traceOrEntries, options = {}) {
    const checked = inspectChain(proof, traceOrEntries);
    const writer = options.writer || View.createProofWriter(proof);
    const items = [], cards = [];
    let number = Number.isInteger(options.number) ? options.number : 1;
    for (let index = 0; index < checked.entries.length; index++) {
      const entry = checked.entries[index];
      const info = inspectStep(checked.info, proof, entry);
      if (!info)
        fail(`第 ${index + 1} 步（${stepName(entry.step) || entry.step.kind}）没有本视图可解释的图卡`);
      let rendered;
      if (info.kind === 'no-neighbor') {
        rendered = writer.card({
          number, before: info.before.slice(), conclusions: info.conclusions,
          css: 'pcount-card pno-mine-neighbor-card',
          describe: api => noNeighborContent(api, proof, info),
        });
      } else if (info.kind === 'clue-unit') {
        rendered = writer.card({
          number, before: info.before.slice(), conclusions: info.conclusions,
          css: 'pcount-card pno-mine-neighbor-prerequisite',
          describe: api => clueUnitContent(api, proof, info),
        });
      } else {
        rendered = writer.card({
          number, before: info.before.slice(), conclusions: info.conclusions,
          css: 'pcount-card pno-mine-neighbor-prerequisite',
          describe: api => snakeDegreeContent(api, proof, info),
        });
      }
      rendered.scope = entry.scope;
      rendered.role = 'derive';
      assertCardShape(rendered, info);
      items.push({ index, entry, info, card: rendered });
      cards.push(rendered);
      number++;
    }
    if (items.length !== checked.entries.length)
      fail('有已核对步骤没有进入任何一张图卡');
    return {
      writer, items, cards,
      html: writer.html(proof, cards, options.assumedCells || []),
      text: writer.text(cards),
    };
  }

  function card(proof, entry, options = {}) {
    if (!entry?.step) return null;
    const rendered = render(proof, undefined, options);
    const index = rendered.items.findIndex(item =>
      item.entry.index === entry.index || same(item.entry.step, entry.step));
    return index >= 0 ? {
      analysis: rendered.items[index].info,
      card: rendered.cards[index],
      writer: rendered.writer,
    } : null;
  }

  return Object.freeze({
    OP, LEGACY_RULE, handles, verify, inspect, inspectStep, card, render,
    html: (proof, trace, options) => render(proof, trace, options).html,
    text: (proof, trace, options) => render(proof, trace, options).text,
  });
});
