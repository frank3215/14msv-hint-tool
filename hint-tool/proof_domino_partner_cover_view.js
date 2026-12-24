/* Reader-facing [D]/[S] partner-cover cards rebuilt from one checked replay entry.
 * Only Core geometry, Engine orthogonality, the shared proofwriter, and the
 * independent partner-cover atom checker are consulted.
 */
(function (root, factory) {
  if (typeof module === 'object' && module.exports)
    module.exports = factory(require('./engine.js'), require('./proof_core.js'),
      require('./proof_view.js'), require('./proof_domino_partner_cover.js'));
  else root.HintProofDominoPartnerCoverView = factory(root.HintEngine, root.HintProofCore,
    root.HintProofView, root.HintProofDominoPartnerCover);
})(typeof self !== 'undefined' ? self : this, function (E, Core, View, PartnerCover) {
  'use strict';

  const { UNK, SAFE, MINE } = Core;
  const OP = PartnerCover.OPERATOR;
  const fail = message => { throw new Error('[D]/[S] 搭档覆盖图卡：' + message); };
  const handles = op => op === OP;
  const stable = value => value === null || typeof value !== 'object' ? JSON.stringify(value)
    : Array.isArray(value) ? '[' + value.map(stable).join(',') + ']'
      : '{' + Object.keys(value).sort().map(key =>
        JSON.stringify(key) + ':' + stable(value[key])).join(',') + '}';
  const same = (a, b) => stable(a) === stable(b);
  const plain = value => !!value && typeof value === 'object' && !Array.isArray(value);
  const fields = (value, keys) => plain(value) && Object.keys(value).every(key => keys.includes(key));
  const valuesOf = value =>
    Array.isArray(value) || ArrayBuffer.isView(value) ? Array.from(value) : null;

  function validState(value, n) {
    return !!value && value.length === n &&
      value.every(cell => cell === UNK || cell === SAFE || cell === MINE);
  }

  function canonicalRef(ref, scope) {
    if (!fields(ref, ['kind', 'scope', 'id']) || typeof scope !== 'string' || !scope) return null;
    const kind = ref.kind === undefined ? 'prop' : ref.kind;
    if ((kind !== 'bound' && kind !== 'prop') || ref.scope !== scope ||
        !Number.isSafeInteger(ref.id) || ref.id < 1) return null;
    return { kind, scope: ref.scope, id: ref.id };
  }

  function normalizeCount(value, n) {
    if (!fields(value, ['cells', 'side', 'value']) ||
        !Array.isArray(value.cells) || !value.cells.length ||
        value.cells.some(cell => !Number.isInteger(cell) || cell < 0 || cell >= n) ||
        (value.side !== 'exact' && value.side !== 'max') ||
        !Number.isInteger(value.value) || value.value < 0 || value.value > value.cells.length)
      return null;
    const cells = value.cells.slice().sort((a, b) => a - b);
    if (new Set(cells).size !== cells.length) return null;
    return { cells, side: value.side, value: value.value };
  }

  function sameCount(a, b) {
    return !!a && !!b && a.side === b.side && a.value === b.value && same(a.cells, b.cells);
  }

  function proofContext(proof, entry) {
    if (!proof || proof.version !== 2 ||
        (proof.domino !== true && proof.snake !== true))
      fail('只支持已校验的 [D] 或 [S] 直接证明');
    const N = proof.N, n = N * N, wall = proof.wall === true;
    if (!Number.isInteger(N) || N < 1 || !Core.validRows(N, proof.rows, wall))
      fail('盘面行无效');
    const initial = Array.from(Core.parseRows(N, proof.rows, wall));
    if (proof.facts !== undefined) {
      const declared = valuesOf(proof.facts);
      if (!validState(declared, n) ||
          declared.some((value, cell) => value !== initial[cell]))
        fail('证书记载的盘面事实与 rows 不符');
    }
    if (!Core.validTarget(proof.target, n)) fail('目标格无效');
    const before = valuesOf(entry?.before);
    if (!validState(before, n)) fail('缺少有效的重放前状态');
    for (let cell = 0; cell < n; cell++)
      if (initial[cell] !== UNK && before[cell] !== initial[cell])
        fail('重放前状态与盘面已知事实冲突');
    const after = valuesOf(entry?.after);
    if (!validState(after, n)) fail('缺少有效的重放后状态');
    if (typeof entry.scope !== 'string' || !entry.scope) fail('重放 scope 无效');
    const ctx = {
      ...proof, N, n, rows: proof.rows.slice(), facts: initial,
      domino: proof.domino === true, snake: proof.snake === true,
      wall, version: 2,
    };
    return { ctx, before, after, scope: entry.scope,
      rule: proof.domino === true ? 'domino' : 'snake' };
  }

  function checkReplayShape(entry, info) {
    const step = entry.step, n = info.before.length;
    if (!step || step.kind !== 'operator' || !handles(step.op))
      fail('步骤不是多米诺搭档覆盖原子');
    if (!fields(step.args, [])) fail('新原子不能携带额外参数');
    if (!Array.isArray(step.children) || step.children.length !== 0 ||
        entry.children !== undefined &&
        (!Array.isArray(entry.children) || entry.children.length !== 0))
      fail('新原子不能包含分支');
    if (!Array.isArray(step.premises) || !step.premises.length ||
        !Array.isArray(entry.premises) || entry.premises.length !== step.premises.length)
      fail('步骤引用与重放前提数量不符');

    const stepRefs = step.premises.map(ref => {
      const canonical = canonicalRef(ref, info.scope);
      if (!canonical) fail('步骤前提引用无效');
      return canonical;
    });
    if (entry.refs !== undefined) {
      if (!Array.isArray(entry.refs) || entry.refs.length !== stepRefs.length ||
          entry.refs.some((ref, index) => {
            const canonical = canonicalRef(ref, info.scope);
            return !canonical || !same(canonical, stepRefs[index]);
          }))
        fail('重放 refs 与步骤引用不匹配');
    }

    if (!Array.isArray(step.claims) || step.claims.length !== 1)
      fail('新原子必须恰有一个结论');
    const claim = step.claims[0], prop = claim?.prop, body = prop?.body;
    if (!Number.isSafeInteger(claim?.id) || claim.id < 1 ||
        !fields(prop, ['theory', 'body']) || prop.theory !== 'bool' ||
        !fields(body, ['cell', 'val']) || !Number.isInteger(body.cell) ||
        body.cell < 0 || body.cell >= n || body.val !== SAFE)
      fail('新原子只能推出一个格的“为空”结论');

    if (!Array.isArray(entry.facts) || entry.facts.length !== 1)
      fail('重放 facts 必须恰含当前为空结论');
    const fact = entry.facts[0];
    if (fact?.kind !== 'prop' || fact.scope !== info.scope ||
        fact.id !== claim.id || !same(fact.content, prop))
      fail('重放 fact 与当前 claim 不匹配');

    const expectedAfter = info.before.slice();
    expectedAfter[body.cell] = SAFE;
    if (!same(info.after, expectedAfter))
      fail('重放后状态与当前为空结论不一致');

    const sources = [];
    for (let i = 0; i < entry.premises.length; i++) {
      const resolved = entry.premises[i];
      if (!plain(resolved) || !fields(resolved, ['ref', 'prop', 'fact']))
        fail('重放前提必须带有 ref、prop 与 fact');
      const ref = canonicalRef(resolved.ref, info.scope);
      if (!ref || !same(ref, stepRefs[i]))
        fail('重放前提引用与步骤引用不匹配');
      if (!plain(resolved.prop) || resolved.prop.theory !== 'count' ||
          !fields(resolved.prop, ['theory', 'body']))
        fail('前提命题必须是普通的恰有或至多计数');
      const factCount = normalizeCount(resolved.fact, n);
      const propCount = normalizeCount(resolved.prop.body, n);
      if (!factCount || !propCount || !sameCount(factCount, propCount))
        fail('前提 fact 与 count prop 不一致');
      const known = factCount.cells.filter(cell => info.before[cell] === MINE).length;
      const remaining = factCount.value - known;
      if (remaining < 0 || remaining > 1)
        fail('扣除已知雷后，计数前提不再至多允许一颗雷');
      const cells = factCount.cells.filter(cell => info.before[cell] === UNK);
      sources.push({
        ref, prop: structuredClone(resolved.prop), fact: structuredClone(resolved.fact),
        countCells: factCount.cells.slice(), cells, side: factCount.side,
        value: factCount.value, known, remaining,
      });
    }
    return { claim, fact, sources };
  }

  function inspect(proof, entry) {
    if (!entry?.step || !handles(entry.step.op)) return null;
    const info = proofContext(proof, entry);
    const { claim, fact, sources } = checkReplayShape(entry, info);
    const target = claim.prop.body.cell;
    if (info.before[target] !== UNK) fail('目标格在重放前已经不是未定格');
    const orth = E.orthNeighbors(info.ctx.N, target).slice().sort((a, b) => a - b);
    if (orth.some(cell => info.before[cell] === MINE)) fail('目标的正交邻格中已有已知雷');
    const partners = orth.filter(cell => info.before[cell] === UNK);
    if (!partners.length) fail('目标没有未知正交邻格');

    for (const source of sources) source.cellSet = new Set(source.cells);
    for (const partner of partners)
      if (!sources.some(source => source.cellSet.has(target) && source.cellSet.has(partner)))
        fail('存在未与目标共同落入至多一雷组的前提搭档');

    const usedByRef = new Map();
    for (const source of sources) {
      const covers = source.cellSet.has(target)
        ? partners.filter(partner => source.cellSet.has(partner)) : [];
      if (!covers.length) continue;
      const key = JSON.stringify(source.ref);
      const existing = usedByRef.get(key);
      if (existing) {
        for (const partner of covers)
          if (!existing.covers.includes(partner)) existing.covers.push(partner);
      } else {
        usedByRef.set(key, { ...source, covers: covers.slice() });
      }
    }
    const usedSources = [...usedByRef.values()]
      .map(source => ({ ...source, covers: source.covers.slice().sort((a, b) => a - b) }));

    const readCells = new Set([target, ...orth]);
    for (const source of sources) for (const cell of source.countCells) readCells.add(cell);
    const reads = [...readCells].filter(cell => info.before[cell] !== UNK)
      .sort((a, b) => a - b).map(cell => ({ cell, val: info.before[cell] }));
    if (entry.reads !== undefined && !same(entry.reads, reads))
      fail('重放 reads 与独立重算的已知格不符');

    const snapshotFacts = sources.map(source => source.ref.kind === 'bound'
      ? { kind: 'bound', scope: source.ref.scope, id: source.ref.id,
        content: structuredClone(source.fact), bound: structuredClone(source.fact) }
      : { kind: 'prop', scope: source.ref.scope, id: source.ref.id,
        content: structuredClone(source.prop) });
    const snapshot = { st: info.before.slice(), facts: snapshotFacts,
      scope: info.scope, version: 2 };
    const checked = PartnerCover.check(info.ctx, snapshot, {
      step: entry.step, claims: entry.step.claims, premises: entry.premises,
    });
    if (!checked || !same(checked.reads, reads))
      fail('真实 entry 的前提、claims 或覆盖关系未通过独立重算');

    return {
      op: OP, scope: info.scope, before: info.before.slice(), after: info.after.slice(),
      conclusions: [{ cell: target, val: SAFE }], target, orth, partners,
      sources: usedSources, allSources: sources.map(source => ({ ...source, cellSet: undefined })),
      reads, claim: { id: claim.id, prop: structuredClone(claim.prop) },
      fact: structuredClone(fact), rule: info.rule,
    };
  }

  function citation(reference, ref) {
    if (typeof reference !== 'function') return '前面的结论';
    const text = reference(structuredClone(ref));
    const value = text == null ? '' : String(text);
    if (!value.trim()) fail('reference 回调必须返回非空的前置结论引用');
    return value;
  }

  function cardContent(api, info, reference) {
    const target = api.letter(info.target);
    const candidates = info.partners.map(cell => api.letter(cell)).join('、');
    const hasKnownSafeNeighbor = info.orth.some(cell => info.before[cell] === SAFE);
    const snake = info.rule === 'snake';
    const lines = [snake
      ? '[S] 每颗雷的上下左右必须紧挨着另一颗雷。'
      : '[D] 每颗雷必须有一个上下左右相邻的雷搭档。'];
    for (const source of info.sources) {
      const group = api.group(source.cells);
      const cited = citation(reference, source.ref);
      lines.push(`由${cited}，${source.known ? '扣除已知雷后，' : ''}` +
        `${group}的未定格中至多有一颗雷。`);
    }
    lines.push(
      `${target}上下左右仍未定的邻格只有${candidates}` +
        `${hasKnownSafeNeighbor ? '；其他邻格已知为空' : ''}。` +
        `这些就是全部可能与${target}${snake ? '上下左右相邻' : '配成雷对'}的格：` +
        `每一格都与${target}同处一个至多一颗雷的组，` +
        `所以它们不能和${target}同时有雷。`,
      snake
        ? `每颗雷的上下左右必须紧挨着另一颗雷，这些格都不能和${target}同时有雷，所以${target}为空。`
        : `每颗雷必须有搭档，这些格都不能与${target}配成雷对，所以${target}为空。`,
    );
    return { title: `${target}为空`, text: lines };
  }

  function atomsOf(groups) {
    const unique = [...new Map(groups.filter(group => group.length > 1)
      .map(group => [group.slice().sort((a, b) => a - b).join(','), group])).values()];
    const sets = unique.map(group => new Set(group));
    const cells = [...new Set(unique.flat())].sort((a, b) => a - b);
    const atoms = new Map();
    for (const cell of cells) {
      const key = sets.map(set => set.has(cell) ? '1' : '0').join('');
      if (!atoms.has(key)) atoms.set(key, []);
      atoms.get(key).push(cell);
    }
    return [...atoms.values()];
  }

  function assertCardShape(rendered, info) {
    if (!same(Array.from(rendered.after), info.after))
      fail('图卡推得的雷空状态与重放后状态不符');
    if (!rendered.opts.letters.has(info.target))
      fail('目标没有单格字母');
    for (const partner of info.partners)
      if (!rendered.opts.letters.has(partner))
        fail('未知正交邻格没有单格字母');
    if (rendered.references.clues.length)
      fail('搭档覆盖卡不能重新引用原始数字线索');
    const atoms = atomsOf(info.sources.map(source => source.cells));
    for (const atom of atoms) {
      if (atom.length < 2) continue;
      for (const cell of atom)
        if (!rendered.opts.regionColors.has(cell))
          fail('含两格以上的计数区域没有着色');
    }
  }

  function card(proof, entry, options = {}) {
    const analysis = inspect(proof, entry);
    if (!analysis) return null;
    const number = Number.isInteger(options.number) ? options.number :
      Number.isInteger(entry.index) ? entry.index + 1 : 1;
    const writer = options.writer || View.createProofWriter(proof);
    const rendered = writer.card({
      number,
      before: analysis.before.slice(),
      conclusions: analysis.conclusions,
      css: 'punified-card pd-domino-partner-cover',
      describe: api => cardContent(api, analysis, options.reference),
    });
    assertCardShape(rendered, analysis);
    return { analysis, card: rendered, writer };
  }

  function renderStep(proof, entry, options = {}) {
    const built = card(proof, entry, options);
    if (!built) return null;
    return {
      ...built,
      html: built.writer.html(proof, [built.card], options.assumedCells || []),
      text: built.writer.text([built.card]),
    };
  }

  function renderTrace(proof, traceOrEntries, options = {}) {
    const entries = Array.isArray(traceOrEntries)
      ? traceOrEntries
      : Array.isArray(traceOrEntries?.steps) ? traceOrEntries.steps : [];
    const writer = options.writer || View.createProofWriter(proof);
    const items = [];
    let nextNumber = Number.isInteger(options.number) ? options.number : null;
    for (const entry of entries) {
      if (!entry?.step || !handles(entry.step.op)) continue;
      const number = nextNumber !== null ? nextNumber++ :
        Number.isInteger(entry.index) ? entry.index + 1 : items.length + 1;
      const built = card(proof, entry, { ...options, number, writer });
      items.push({
        number, op: built.analysis.op, analysis: built.analysis,
        card: built.card,
        html: writer.html(proof, [built.card], options.assumedCells || []),
        text: writer.text([built.card]),
      });
    }
    return {
      writer, items, cards: items.map(item => item.card),
      analyses: items.map(item => item.analysis),
      html: items.map(item => item.html).join(''),
      text: items.map(item => item.text).join('\n'),
    };
  }

  function render(proof, traceOrEntry, options = {}) {
    if (traceOrEntry && !Array.isArray(traceOrEntry) &&
        traceOrEntry.step && !traceOrEntry.steps)
      return renderStep(proof, traceOrEntry, options);
    return renderTrace(proof, traceOrEntry, options);
  }

  function html(proof, traceOrEntry, options = {}) {
    const rendered = render(proof, traceOrEntry, options);
    return rendered ? rendered.html : '';
  }

  function text(proof, traceOrEntry, options = {}) {
    const rendered = render(proof, traceOrEntry, options);
    return rendered ? rendered.text : '';
  }

  return Object.freeze({
    OP, handles, inspect, card, render, renderStep, renderTrace, html, text,
  });
});
