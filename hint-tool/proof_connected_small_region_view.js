/* Reader-facing cards for a checked connected-small-region proof.
 *
 * A simple source/sum -> connected-region -> count-fill trace keeps its single
 * compact card.  When a checked root trace also contains a supported partner
 * cover before the region step, or when the region step feeds a final unique
 * intersection, the complete chain is rebuilt from an independent public
 * replay.  Every entry independently calls Certificate.verifyProof and requires
 * the supplied trace to equal the full replayed trace field for field.  A
 * region step immediately followed by count-fill with the same conclusion is
 * merged into one card while every step remains mapped through recordIndices.
 * No step is skipped and no outside fact is injected.
 */
(function (root, factory) {
  if (typeof module === 'object' && module.exports)
    module.exports = factory(require('./proof_core.js'), require('./proof_view.js'),
      require('./proof_certificate.js'), require('./proof_connected_small_region.js'),
      require('./proof_composition.js'), require('./proof_domino_partner_cover_view.js'));
  else root.HintProofConnectedSmallRegionView =
    factory(root.HintProofCore, root.HintProofView,
      root.HintProofCertificate, root.HintProofConnectedSmallRegion,
      root.HintProofComposition, root.HintProofDominoPartnerCoverView);
})(typeof self !== 'undefined' ? self : this, function (Core, View, Certificate, Region, Composition, DominoPartnerCoverView) {
  'use strict';

  const OP = Region.OPERATOR;
  const DOMINO_OP = DominoPartnerCoverView?.OP || 'bool.domino-partner-cover-safe';
  const UNIQUE_OP = 'bool.unique-intersection';
  const { UNK, SAFE, MINE } = Core;
  const BANNED = /容量|名额|份雷|计数扣减|联立|反证|分类|假设|枚举|矛盾|如果|若|有雷时|undefined|NaN|\u0001|\u0002/i;
  const fail = message => { throw new Error('连通小片图卡：' + message); };
  const plain = value => !!value && typeof value === 'object' && !Array.isArray(value);
  const stripHtml = value => String(value || '').replace(/<[^>]*>/g, '');
  const sorted = values => Array.from(values).sort((a, b) => a - b);
  const normalize = value => {
    if (value === null || typeof value !== 'object') return value;
    if (ArrayBuffer.isView(value)) return Array.from(value);
    if (Array.isArray(value)) return value.map(normalize);
    return Object.fromEntries(Object.keys(value).sort()
      .filter(key => value[key] !== undefined)
      .map(key => [key, normalize(value[key])]));
  };
  const stable = value => JSON.stringify(normalize(value));
  const same = (a, b) => stable(a) === stable(b);
  function exactSame(a, b) {
    if (a === b) return true;
    if (a === null || b === null || typeof a !== 'object' || typeof b !== 'object') return false;
    if (ArrayBuffer.isView(a) || ArrayBuffer.isView(b)) {
      if (!ArrayBuffer.isView(a) || !ArrayBuffer.isView(b) || a.length !== b.length) return false;
      for (let i = 0; i < a.length; i++) if (!exactSame(a[i], b[i])) return false;
      return true;
    }
    if (Array.isArray(a) || Array.isArray(b)) {
      if (!Array.isArray(a) || !Array.isArray(b) || a.length !== b.length) return false;
      for (let i = 0; i < a.length; i++) if (!exactSame(a[i], b[i])) return false;
      return true;
    }
    const keysA = Object.keys(a), keysB = Object.keys(b);
    if (keysA.length !== keysB.length) return false;
    for (const key of keysA)
      if (!Object.prototype.hasOwnProperty.call(b, key) || !exactSame(a[key], b[key])) return false;
    return true;
  }

  function refOf(value, defaultKind = 'prop') {
    if (!plain(value)) return null;
    const kind = value.kind === undefined ? defaultKind : value.kind;
    if (!['prop', 'bound', 'clue', 'total'].includes(kind)) return null;
    if (kind === 'clue') {
      if (!Number.isInteger(value.cell) || value.cell < 0) return null;
      return value.value === undefined
        ? { kind, cell: value.cell }
        : { kind, cell: value.cell, value: value.value };
    }
    if (kind === 'total') {
      if (value.cell !== undefined) return null;
      if (value.side !== undefined && value.side !== 'exact') return null;
      return value.value === undefined ? { kind } : { kind, value: value.value };
    }
    if (typeof value.scope !== 'string' || !value.scope ||
        !Number.isSafeInteger(value.id) || value.id < 1) return null;
    return { kind, scope: value.scope, id: value.id };
  }

  function factKey(ref) {
    return ref ? `${ref.kind || 'prop'}\u0000${ref.scope}\u0000${ref.id}` : '';
  }

  function countBody(value, n) {
    if (!plain(value) || Object.keys(value).some(key => !['cells', 'side', 'value'].includes(key)) ||
        !Array.isArray(value.cells) || !value.cells.length ||
        value.cells.some(cell => !Number.isInteger(cell) || cell < 0 || cell >= n) ||
        new Set(value.cells).size !== value.cells.length ||
        !['min', 'max', 'exact'].includes(value.side) ||
        !Number.isInteger(value.value) || value.value < 0 || value.value > value.cells.length)
      return null;
    return { cells: sorted(value.cells), side: value.side, value: value.value };
  }

  function storedCount(fact, n) {
    if (!plain(fact)) return null;
    if (fact.kind === 'bound') return countBody(fact.content || fact.bound, n);
    if (fact.kind === 'prop' && fact.content?.theory === 'count')
      return countBody(fact.content.body, n);
    return null;
  }

  function validState(cells, n) {
    return Array.isArray(cells) && cells.length === n &&
      cells.every(value => value === UNK || value === SAFE || value === MINE);
  }

  function proofContext(proof, allowMineTarget = false) {
    if (!proof || proof.version !== 2 || proof.mode !== 'direct' ||
        !proof.root || proof.root.scope !== 'root' || proof.root.direct !== true)
      fail('只支持根作用域的 v2 直接证明');
    const N = proof.N, n = N * N;
    if (!Number.isInteger(N) || N < 1 || !Core.validRows(N, proof.rows) ||
        !Core.validTarget(proof.target, n) ||
        !(allowMineTarget ? [0, 1].includes(proof.target.value) : proof.target.value === 0))
      fail('盘面或目标无效');
    if (!(proof.snake === true || proof.conn === true))
      fail('缺少 [S] 或 [C] 连通规则');
    if (proof.liar === true || proof.wall === true || proof.multi === true ||
        proof.cross === true || proof.e === true || proof.p === true ||
        proof.cancellation === true)
      fail('本图卡只解释普通计数来源');
    const initial = Array.from(Core.parseRows(N, proof.rows));
    if (proof.facts !== undefined && !same(Array.from(proof.facts), initial))
      fail('证明的初始盘面与 rows 不符');
    return {
      N, n, initial, adj: Core.buildAdj(N),
      clues: Array.isArray(proof.clues) ? proof.clues : [],
      snake: proof.snake === true, conn: proof.conn === true,
      total: Number.isInteger(proof.total) ? proof.total : null,
      target: proof.target.cell, targetValue: proof.target.value,
    };
  }

  function factFromEntry(entry, stepIndex, n) {
    const facts = entry?.facts;
    if (!Array.isArray(facts) || facts.length !== 1) fail(`第 ${stepIndex + 1} 步必须恰好发表一条事实`);
    const fact = facts[0];
    const body = storedCount(fact, n);
    if (!body || fact.scope !== entry.scope || !Number.isSafeInteger(fact.id) || fact.id < 1)
      fail(`第 ${stepIndex + 1} 步的已发表计数事实无效`);
    return { fact, body };
  }

  function verifySourceStep(ctx, factMap, entry, stepIndex) {
    const { N, n, initial } = ctx;
    const step = entry.step;
    if (!same(entry.before, initial) || !same(entry.after, initial))
      fail(`第 ${stepIndex + 1} 步的计数组来源不得改变盘面`);
    if (!plain(step.bound) || !Array.isArray(step.rule?.from) || step.rule.from.length !== 1 ||
        !Array.isArray(entry.premises) || entry.premises.length !== 1)
      fail(`第 ${stepIndex + 1} 步的来源结构无效`);
    const bound = countBody(step.bound, n);
    if (!bound) fail(`第 ${stepIndex + 1} 步的计数界无效`);
    const { fact, body } = factFromEntry(entry, stepIndex, n);
    if (!same(body, bound) || fact.id !== step.id || fact.kind !== 'bound')
      fail(`第 ${stepIndex + 1} 步发表的事实与其声明不符`);
    const from = refOf(step.rule.from[0], 'total');
    if (!from || !same(refOf(entry.refs?.[0], 'total'), from))
      fail(`第 ${stepIndex + 1} 步的来源引用无效`);
    let expected;
    if (from.kind === 'total') {
      if (ctx.total === null || from.value !== undefined && from.value !== ctx.total)
        fail(`第 ${stepIndex + 1} 步未获授权的总雷数`);
      const flags = initial.filter(value => value === MINE).length;
      const unknown = initial.flatMap((value, cell) => value === UNK ? [cell] : []);
      if (!unknown.length || ctx.total < flags || ctx.total - flags > unknown.length)
        fail(`第 ${stepIndex + 1} 步的总雷数与盘面冲突`);
      expected = { cells: unknown, side: 'exact', value: ctx.total - flags };
    } else if (from.kind === 'clue') {
      const clue = ctx.clues.find(item => item && item.cell === from.cell &&
        (from.value === undefined || item.value === from.value));
      if (!clue || !Number.isInteger(clue.value)) fail(`第 ${stepIndex + 1} 步引用了未授权线索`);
      const adjacent = ctx.adj[from.cell] || [];
      const flags = adjacent.filter(cell => initial[cell] === MINE).length;
      const unknown = adjacent.filter(cell => initial[cell] === UNK).sort((a, b) => a - b);
      const value = clue.value - flags;
      if (value < 0 || value > unknown.length) fail(`第 ${stepIndex + 1} 步的线索与盘面冲突`);
      expected = { cells: unknown, side: 'exact', value };
      const source = entry.premises[0]?.source;
      if (source && (!same(source.cells, unknown) || source.side !== 'exact' ||
          source.value !== value || source.known !== flags ||
          !source.clue || source.clue.cell !== clue.cell || source.clue.value !== clue.value))
        fail(`第 ${stepIndex + 1} 步的线索读取记录不符`);
    } else {
      fail(`第 ${stepIndex + 1} 步只允许规范总雷数或已授权普通线索`);
    }
    if (!same(bound, expected) ||
        !same(entry.premises[0].ref, step.rule.from[0]) ||
        !same(entry.premises[0].fact, expected))
      fail(`第 ${stepIndex + 1} 步声明的计数界与盘面不符`);
    return {
      index: stepIndex, fact, body: expected, step, kind: 'source',
      from: [from], deps: [],
    };
  }

  function verifySumStep(ctx, factMap, entry, stepIndex) {
    const { n, initial } = ctx;
    const step = entry.step;
    if (!same(entry.before, initial) || !same(entry.after, initial))
      fail(`第 ${stepIndex + 1} 步的合计不得改变盘面`);
    if (!plain(step.bound) || !Array.isArray(step.rule?.from) ||
        !step.rule.from.length || !Array.isArray(entry.premises) ||
        entry.premises.length !== step.rule.from.length)
      fail(`第 ${stepIndex + 1} 步的合计结构无效`);
    const bound = countBody(step.bound, n);
    if (!bound || !['min', 'exact'].includes(bound.side))
      fail(`第 ${stepIndex + 1} 步的合计结果无效`);
    const { fact, body } = factFromEntry(entry, stepIndex, n);
    if (!same(body, bound) || fact.id !== step.id || fact.kind !== 'bound')
      fail(`第 ${stepIndex + 1} 步发表的事实与其声明不符`);
    const refs = step.rule.from.map(item => refOf(item, 'bound'));
    if (refs.some(ref => !ref || !['bound', 'prop'].includes(ref.kind)) ||
        !same((entry.refs || []).map(item => refOf(item, 'bound')), refs))
      fail(`第 ${stepIndex + 1} 步的合计引用无效`);
    const parts = refs.map(ref => factMap.get(factKey(ref)));
    if (parts.some(part => !part))
      fail(`第 ${stepIndex + 1} 步引用了当前不可见的计数事实`);
    if (parts.some(part => !['min', 'exact'].includes(part.body.side)) ||
        bound.side === 'exact' && parts.some(part => part.body.side !== 'exact'))
      fail(`第 ${stepIndex + 1} 步的合计方向与输入不符`);
    const seen = new Set();
    for (const part of parts)
      for (const cell of part.body.cells) {
        if (seen.has(cell)) fail(`第 ${stepIndex + 1} 步重复计算了同一格`);
        seen.add(cell);
      }
    const cells = sorted(seen);
    const value = parts.reduce((sum, part) => sum + part.body.value, 0);
    if (!same(bound.cells, cells) || bound.value !== value)
      fail(`第 ${stepIndex + 1} 步的合计结果与输入不符`);
    for (let i = 0; i < parts.length; i++) {
      if (!same(entry.premises[i].ref, step.rule.from[i]) ||
          !same(entry.premises[i].fact, parts[i].body))
        fail(`第 ${stepIndex + 1} 步的合计前提记录不符`);
    }
    return {
      index: stepIndex, fact, body: expectedCount(bound), step, kind: 'sum',
      from: refs, deps: parts.map(part => part.factRef),
    };
  }

  function expectedCount(bound) {
    return { cells: bound.cells.slice(), side: bound.side, value: bound.value };
  }

  function verifyFillStep(ctx, analysis, entry, stepIndex) {
    const step = entry.step;
    if (!same(entry.before, analysis.before)) fail('收尾步骤前的盘面与零上界步骤不符');
    const expectedAfter = analysis.before.slice();
    for (const cell of analysis.unknown) {
      if (expectedAfter[cell] !== UNK) fail('待填空的格已经是已知状态');
      expectedAfter[cell] = SAFE;
    }
    if (!same(entry.after, expectedAfter) || !same(expectedAfter, analysis.after))
      fail('收尾步骤重放后的盘面不符');
    if (Array.isArray(entry.facts) && entry.facts.length)
      fail('收尾步骤不能另行发表计数事实');
    if (step.kind === 'derive' && step.rule?.type === 'count-fill') {
      const from = refOf(step.rule.from);
      if (!from || from.kind !== 'prop' || !same(entry.refs, [step.rule.from]) ||
          !same(step.rule.from, { kind: 'prop', scope: entry.scope, id: analysis.claimId }) ||
          !Array.isArray(entry.premises) || entry.premises.length !== 1 ||
          !same(entry.premises[0].ref, step.rule.from) ||
          !same(entry.premises[0].fact, { cells: analysis.unknown, side: 'max', value: 0 }))
        fail('收尾步骤没有只引用刚发表的零上界');
      const conclusions = Array.isArray(step.conclusions) ? step.conclusions : [];
      if (conclusions.length !== analysis.unknown.length ||
          !same(conclusions.map(item => item?.cell).sort((a, b) => a - b), analysis.unknown) ||
          conclusions.some(item => !plain(item) || item.val !== SAFE))
        fail('收尾步骤的逐格结论与零上界格组不符');
      return;
    }
    fail(`第 ${stepIndex + 1} 步不是 count-fill 收尾`);
  }

  function traceContext(proof, trace, allowMineTarget = false) {
    const ctx = proofContext(proof, allowMineTarget);
    if (!trace || trace.version !== 2 || trace.status !== 'proved' ||
        trace.finish?.type !== 'goal' || trace.scope !== 'root')
      fail('需要已证明的根作用域完整 trace');
    if ((trace.imports || []).length || (trace.assumptions || []).length ||
        trace.children !== undefined && (!Array.isArray(trace.children) || trace.children.length))
      fail('trace 含未解释的导入、假设或子证明');
    if (!same(trace.target, proof.target)) fail('trace 目标与证明目标不符');
    if (!same(trace.before, ctx.initial) ||
        trace.assumed !== undefined && !same(trace.assumed, ctx.initial))
      fail('trace 起点与盘面已知事实不符');
    const rootSteps = proof.root?.steps;
    if (!Array.isArray(trace.steps) || !trace.steps.length ||
        !Array.isArray(rootSteps) || rootSteps.length !== trace.steps.length)
      fail('证明根步骤与 trace 长度不符');
    for (let i = 0; i < trace.steps.length; i++) {
      const entry = trace.steps[i];
      if (!entry || !same(entry.step, rootSteps[i]) ||
          Array.isArray(entry.children) && entry.children.length)
        fail(`trace 第 ${i + 1} 步与证明根步骤不符`);
    }
    return ctx;
  }

  function verifyCompleteTrace(proof, supplied) {
    if (!Certificate?.verifyProof) fail('公共 Certificate.verifyProof 不可用');
    const verified = Certificate.verifyProof(structuredClone(proof));
    if (!verified?.ok || !plain(verified.trace) ||
        !Array.isArray(verified.trace.steps) || !verified.trace.steps.length)
      fail('公共 Certificate.verifyProof 失败：' +
        ((verified?.errors || ['未返回完整 trace']).join('；')));
    const trace = verified.trace;
    if (!exactSame(supplied, trace))
      fail('传入的 trace 与公共重放的完整 trace 不一致');
    return trace;
  }

  function analyzeReplay(proof, trace) {
    const ctx = traceContext(proof, trace);
    const entries = trace.steps;
    const atomIndices = [];
    for (let i = 0; i < entries.length; i++)
      if (entries[i].step?.op === OP) atomIndices.push(i);
    if (atomIndices.length !== 1) fail('完整 trace 必须恰有一个连通小片步骤');
    const atomIndex = atomIndices[0];
    if (atomIndex !== entries.length - 2) fail('零上界步骤后必须紧接最后一步 count-fill');
    const factMap = new Map();
    const records = [];
    for (let i = 0; i < atomIndex; i++) {
      const entry = entries[i], step = entry.step;
      let record;
      if (step.kind === 'bound' && step.rule?.type === 'source')
        record = verifySourceStep(ctx, factMap, entry, i);
      else if (step.kind === 'bound' && step.rule?.type === 'sum')
        record = verifySumStep(ctx, factMap, entry, i);
      else
        fail(`第 ${i + 1} 步不是本图卡可解释的计数来源或合计`);
      const key = factKey({ kind: record.fact.kind, scope: record.fact.scope, id: record.fact.id });
      if (factMap.has(key)) fail('trace 中出现了重复事实编号');
      record.factRef = key;
      factMap.set(key, record);
      records.push(record);
    }

    const atomEntry = entries[atomIndex];
    if (!same(atomEntry.before, ctx.initial) || !same(atomEntry.after, atomEntry.before))
      fail('零上界步骤前后的盘面应保持不变');
    const snapshot = {
      st: atomEntry.before.slice(),
      facts: records.map(record => ({
        kind: record.fact.kind, scope: record.fact.scope,
        id: record.fact.id, content: record.fact.content,
      })),
      scope: atomEntry.scope || 'root',
      version: 2,
    };
    if (!Array.isArray(atomEntry.step.premises) || atomEntry.step.premises.length !== 1 ||
        !Array.isArray(atomEntry.step.claims) || atomEntry.step.claims.length !== 1)
      fail('零上界步骤必须恰有一个前提和一条声明');
    const ruleCtx = {
      N: ctx.N, snake: ctx.snake, conn: ctx.conn,
      total: ctx.total === null ? undefined : ctx.total,
    };
    const checked = Region.check(ruleCtx, snapshot, {
      step: atomEntry.step,
      claims: atomEntry.step.claims.map(claim => ({ id: claim.id, prop: claim.prop })),
      premises: atomEntry.premises,
    });
    if (!checked) fail('零上界步骤未通过独立连通小片检查');
    const orderedReads = values => Array.isArray(values)
      ? values.slice().sort((a, b) => a.cell - b.cell) : null;
    if (atomEntry.reads !== undefined &&
        !same(orderedReads(atomEntry.reads), orderedReads(checked.reads)))
      fail('零上界步骤的读取记录与重算不符');
    const claim = atomEntry.step.claims[0];
    const premiseRef = refOf(atomEntry.step.premises[0], 'prop');
    if (!premiseRef || !['bound', 'prop'].includes(premiseRef.kind) ||
        !atomEntry.premises?.[0] || !same(atomEntry.premises[0].ref, atomEntry.step.premises[0]))
      fail('零上界步骤的前提引用无效');
    const premiseNode = factMap.get(factKey(premiseRef));
    if (!premiseNode) fail('零上界步骤引用了 trace 中不可见的事实');
    if (!same(atomEntry.premises[0].fact, premiseNode.body))
      fail('零上界步骤记录的前提事实与 trace 不一致');
    const inspected = Region.inspect(ruleCtx, snapshot, atomEntry.premises[0], claim.prop);
    if (!inspected) fail('零上界步骤的结论与独立重算不符');
    const unknown = inspected.unknown.slice();
    if (unknown.length !== claim.prop.body.cells.length ||
        !unknown.includes(ctx.target) || atomEntry.before[ctx.target] !== UNK)
      fail('零上界结论未包含待证目标格');
    const atomFact = {
      kind: 'prop', scope: atomEntry.scope, id: claim.id, content: claim.prop,
    };
    if (!Array.isArray(atomEntry.facts) || atomEntry.facts.length !== 1 ||
        !same(atomEntry.facts[0], atomFact))
      fail('零上界步骤发表的事实与声明不符');

    // Every earlier step must feed the zero upper bound through a visible
    // fact chain; an unrelated step would make this one card incomplete.
    const used = new Set();
    const visiting = new Set();
    const walk = key => {
      if (used.has(key)) return;
      if (visiting.has(key)) fail('事实依赖链出现循环');
      const node = factMap.get(key);
      if (!node) fail('零上界前提引用了不可见事实');
      visiting.add(key);
      used.add(key);
      for (const dep of node.deps) walk(dep);
      visiting.delete(key);
    };
    walk(premiseNode.factRef);
    const usedRecords = records.filter(record => used.has(record.factRef));
    if (usedRecords.length !== records.length)
      fail('trace 含有未进入目标推导的计数步骤');

    const sourceRecords = usedRecords.filter(record => record.kind === 'source');
    const sawTotal = sourceRecords.some(record => record.from[0]?.kind === 'total');
    const clueCells = [];
    const sourceGroups = [];
    for (const record of sourceRecords)
      if (record.from[0]?.kind === 'clue') {
        const cell = record.from[0].cell;
        if (!clueCells.includes(cell)) clueCells.push(cell);
        sourceGroups.push({
          clue: cell, cells: record.body.cells.slice(),
          side: record.body.side, value: record.body.value,
        });
      }
    for (let i = 0; i < sourceGroups.length; i++)
      for (let j = i + 1; j < sourceGroups.length; j++)
        if (sourceGroups[i].cells.some(cell => sourceGroups[j].cells.includes(cell)))
          fail('合计来源的格组发生重叠');
    if (!sawTotal && !clueCells.length) fail('零上界前提没有可解释的计数来源');
    for (const cell of clueCells)
      if (!ctx.clues.some(item => item && item.cell === cell && Number.isInteger(item.value)))
        fail('计数来源引用了未授权线索');

    const before = atomEntry.before.slice();
    const after = before.slice();
    for (const cell of unknown) after[cell] = SAFE;
    const fillEntry = entries[atomIndex + 1];
    verifyFillStep(ctx, {
      before, after, unknown, claimId: claim.id,
    }, fillEntry, atomIndex + 1);
    if (after[ctx.target] !== SAFE || fillEntry.after[ctx.target] !== SAFE)
      fail('目标格在最终步骤后仍不是空');

    return {
      N: ctx.N, mode: inspected.mode, initial: ctx.initial,
      before, after, initialAfter: fillEntry.after.slice(),
      target: ctx.target, unknown, component: inspected.component,
      componentSize: inspected.componentSize, flags: inspected.flags,
      lowerBound: inspected.lowerBound, premise: inspected.premise,
      premiseBody: premiseNode.body, clueCells, sourceGroups, sawTotal,
      claimId: claim.id, atomIndex, traceSteps: entries.length,
      beforeFlags: before.filter(value => value === MINE).length,
    };
  }

  function analyze(proof, trace) {
    return analyzeReplay(proof, verifyCompleteTrace(proof, trace));
  }

  function sourceText(api, analysis) {
    const bound = analysis.lowerBound;
    const flags = analysis.beforeFlags;
    const groups = analysis.sourceGroups;
    const clues = groups.map(group => api.clue(group.clue));
    if (analysis.sawTotal) {
      return flags
        ? `全盘至少有 ${bound} 颗雷，盘面已有的 ${flags} 颗旗也计入其中。`
        : `全盘至少有 ${bound} 颗雷。`;
    }
    const residual = analysis.premise.residual;
    let line;
    if (groups.length === 1) {
      line = `由${clues[0]}看到的 ${groups[0].cells.length} 个未知格，至少有 ${residual} 颗雷。`;
    } else {
      const parts = groups.map((group, i) =>
        `由${clues[i]}看到的 ${group.cells.length} 个未知格至少有 ${group.value} 颗雷`);
      const disjoint = groups.length === 2
        ? '这两组未知格互不重叠'
        : '这些组看到的未知格两两互不重叠';
      line = `${parts.join('，')}；${disjoint}，合起来至少有 ${residual} 颗雷。`;
    }
    if (flags) {
      line += `盘面另有 ${flags} 颗旗，所以全盘至少有 ${bound} 颗雷。`;
    } else {
      line += `所以全盘至少有 ${bound} 颗雷。`;
    }
    return line;
  }

  function cardText(api, analysis) {
    const modeLine = analysis.mode === 'snake'
      ? '按 [S]，所有雷必须上下左右连成一片。'
      : '按 [C]，所有雷必须沿上下左右或斜向连成一片。';
    const lines = [
      sourceText(api, analysis),
      modeLine,
      `全盘至少有 ${analysis.lowerBound} 颗雷，所以雷所在的这一片至少有 ${analysis.lowerBound} 格。`,
    ];
    if (analysis.unknown.length > 1) {
      const region = api.group(analysis.unknown);
      lines.push(`已知安全格把盘面隔开，${region}只有 ${analysis.componentSize} 格，放不下这么多雷。` +
        `所以${region}没有雷，${region}里的未知格全为空。`);
      lines.push(`这一关系的通用说明见${api.wiki('connected-small-region-empty', '雷连成一片时小片放不下全部雷')}。`);
      return { title: `${region}全为空`, text: lines };
    }
    const name = api.letter(analysis.unknown[0]);
    lines.push(`已知安全格把盘面隔开，${name}所在的这一片只有 1 格，放不下这么多雷。` +
      `所以${name}为空。`);
    lines.push(`这一关系的通用说明见${api.wiki('connected-small-region-empty', '雷连成一片时小片放不下全部雷')}。`);
    return { title: `${name} 为空`, text: lines };
  }

  function checkCard(card, analysis) {
    const title = stripHtml(card.title).trim();
    const body = [card.title, card.text, card.figureCaption].map(stripHtml).join('');
    if (BANNED.test(body)) fail('正文含不允许的抽象术语或占位符');
    if (!same(Array.from(card.after), analysis.initialAfter))
      fail('图卡后的状态与最终 count-fill 重放不符');
    if (analysis.before[analysis.target] !== UNK || card.after[analysis.target] !== SAFE)
      fail('图卡必须在结论中把目标标为空');
    if (!same(sorted(card.opts.newCells), analysis.unknown))
      fail('图卡新增空格必须恰为连通片的未知格');
    if (analysis.unknown.length > 1) {
      if (title !== '蓝区全为空') fail('多格结论的标题必须写蓝区全为空');
      for (const cell of analysis.unknown)
        if (card.opts.regionColors.get(cell) !== 'blue')
          fail('多格连通片没有完整染成蓝区');
      for (const [cell, color] of card.opts.regionColors)
        if (color === 'blue' && !analysis.unknown.includes(cell))
          fail('蓝区染色超出了连通片的未知格');
      for (const cell of analysis.unknown)
        if (card.opts.letters.has(cell))
          fail('多格连通片不应逐格添加字母');
    } else {
      if (title !== 'A 为空') fail('单格结论的标题必须写 A 为空');
      if (card.opts.letters.get(analysis.target) !== 'A')
        fail('单格目标必须标为 A');
      if (card.opts.regionColors.size)
        fail('单格结论不应再染成多格色区');
    }
    const usedClues = sorted(card.references.clues);
    if (!same(usedClues, sorted(analysis.clueCells)))
      fail('正文线索引用与 trace 中的授权来源不符');
    for (const cell of analysis.clueCells)
      if (!card.opts.clueBadges.has(cell)) fail('正文线索缺少序号标记');
  }

  function chainNeeded(proof, trace) {
    return proof?.target?.value === 1 ||
      trace.steps.some(entry => [DOMINO_OP, UNIQUE_OP].includes(entry?.step?.op));
  }

  function proofRef(number) {
    return `<button type="button" class="proof-ref" data-proof-ref="${number}" ` +
      `aria-label="跳转到结论 ${number}">结论 ${number}</button>`;
  }

  function scopedKey(ref, defaultKind = 'prop') {
    const canonical = refOf(ref, defaultKind);
    return canonical && ['bound', 'prop'].includes(canonical.kind)
      ? factKey(canonical) : null;
  }

  function registerChainFact(allFacts, fact, entry, stepIndex) {
    const key = scopedKey({ kind: fact?.kind, scope: fact?.scope, id: fact?.id });
    if (!key || !['bound', 'prop'].includes(fact.kind))
      fail(`第 ${stepIndex + 1} 步发表了无效事实`);
    if (allFacts.has(key)) fail(`第 ${stepIndex + 1} 步重复发表同一事实`);
    allFacts.set(key, fact);
    return key;
  }

  function checkChainCard(card, entries, recordIndices) {
    if (!card || !Array.isArray(card.after) || !Array.isArray(recordIndices) ||
        !recordIndices.length ||
        recordIndices.some((index, i) => !Number.isInteger(index) || index < 0 ||
          index >= entries.length || i > 0 && index !== recordIndices[i - 1] + 1))
      fail('图卡的重放步骤归属无效');
    const firstIndex = recordIndices[0], lastIndex = recordIndices.at(-1);
    const label = recordIndices.length === 1
      ? `第 ${firstIndex + 1} 步` : `第 ${firstIndex + 1}–${lastIndex + 1} 步`;
    const body = [card.title, card.text, card.figureCaption].map(stripHtml).join('');
    if (BANNED.test(body)) fail(`${label}图卡含不允许的抽象术语或占位符`);
    if (!Array.isArray(card.recordIndices) || !same(card.recordIndices, recordIndices))
      fail(`${label}图卡的 recordIndices 归属不符`);
    if (!same(card.before, entries[firstIndex].before))
      fail(`${label}图卡的盘面时机与重放前状态不符`);
    if (!same(card.after, entries[lastIndex].after))
      fail(`${label}图卡的盘面结果与重放后状态不符`);
  }

  function attachChainMeta(card, entry, recordIndices) {
    card.before = Array.from(entry.before);
    card.scope = entry.scope || 'root';
    card.role = 'derive';
    if (recordIndices) card.recordIndices = recordIndices.slice();
    return card;
  }

  function sourceDescribe(ctx, record) {
    return api => {
      const from = record.from[0];
      if (from.kind === 'clue') {
        return {
          title: api.count(record.body),
          text: [api.citeCount({ source: api.clue(from.cell), fact: record.body })],
        };
      }
      const flags = ctx.initial.filter(value => value === MINE).length;
      return {
        title: api.count(record.body),
        text: [`全盘共有 ${ctx.total} 颗雷` +
          (flags ? `，盘面已有 ${flags} 颗旗` : '') +
          `，所以${api.count(record.body)}。`],
      };
    };
  }

  function sumDescribe(record, countFacts) {
    return api => {
      const parts = record.from.map(ref => countFacts.get(scopedKey(ref, 'bound')).body);
      return {
        title: api.count(record.body),
        text: [api.addBounds({ parts, result: record.body })],
      };
    };
  }

  function inspectChainAtom(ctx, atomEntry, atomIndex, countRecords, countFacts, allFacts) {
    if (!same(atomEntry.before, atomEntry.after))
      fail('零上界步骤不得改变盘面');
    const snapshot = {
      st: Array.from(atomEntry.before),
      facts: countRecords.map(record => ({
        kind: record.fact.kind, scope: record.fact.scope,
        id: record.fact.id, content: record.fact.content,
      })),
      scope: atomEntry.scope || 'root',
      version: 2,
    };
    const step = atomEntry.step;
    if (!Array.isArray(step.premises) || step.premises.length !== 1 ||
        !Array.isArray(step.claims) || step.claims.length !== 1)
      fail('零上界步骤必须恰有一个前提和一条声明');
    const ruleCtx = {
      N: ctx.N, snake: ctx.snake, conn: ctx.conn,
      total: ctx.total === null ? undefined : ctx.total,
    };
    const checked = Region.check(ruleCtx, snapshot, {
      step,
      claims: step.claims.map(claim => ({ id: claim.id, prop: claim.prop })),
      premises: atomEntry.premises,
    });
    if (!checked) fail('零上界步骤未通过独立连通小片检查');
    const orderedReads = values => Array.isArray(values)
      ? values.slice().sort((a, b) => a.cell - b.cell) : null;
    if (atomEntry.reads !== undefined &&
        !same(orderedReads(atomEntry.reads), orderedReads(checked.reads)))
      fail('零上界步骤的读取记录与重算不符');
    const claim = step.claims[0];
    const premiseRef = refOf(step.premises[0], 'prop');
    if (!premiseRef || !['bound', 'prop'].includes(premiseRef.kind) ||
        !atomEntry.premises?.[0] || !same(atomEntry.premises[0].ref, step.premises[0]))
      fail('零上界步骤的前提引用无效');
    const premiseNode = countFacts.get(factKey(premiseRef));
    if (!premiseNode) fail('零上界步骤引用了 trace 中不可见的计数事实');
    if (!same(atomEntry.premises[0].fact, premiseNode.body))
      fail('零上界步骤记录的前提事实与 trace 不一致');
    const inspected = Region.inspect(ruleCtx, snapshot, atomEntry.premises[0], claim.prop);
    if (!inspected) fail('零上界步骤的结论与独立重算不符');
    const unknown = inspected.unknown.slice();
    if (!unknown.length || unknown.some(cell => atomEntry.before[cell] !== UNK))
      fail('零上界结论含有当前并非未知的格');
    const atomFact = {
      kind: 'prop', scope: atomEntry.scope || 'root',
      id: claim.id, content: claim.prop,
    };
    if (!Array.isArray(atomEntry.facts) || atomEntry.facts.length !== 1 ||
        !same(atomEntry.facts[0], atomFact))
      fail('零上界步骤发表的事实与声明不符');
    const atomRef = { kind: 'prop', scope: atomFact.scope, id: atomFact.id };
    const atomKey = registerChainFact(allFacts, atomFact, atomEntry, atomIndex);
    if (countFacts.has(atomKey)) fail('零上界步骤复用了已有计数事实编号');
    countFacts.set(atomKey, {
      factRef: atomKey, fact: atomFact, body: inspected.claim.body,
      kind: 'atom', deps: [premiseNode.factRef],
    });
    return {
      claim, inspected, unknown, atomFact, atomRef, atomKey,
      premiseNode, claimId: claim.id,
    };
  }

  function atomDescribe(atom, premiseNumber, mergedFill = false) {
    return api => {
      const { inspected, unknown } = atom;
      const plural = unknown.length > 1;
      const region = plural ? api.group(unknown) : api.letter(unknown[0]);
      const source = atom.premiseNode.body;
      const flags = inspected.premise.flags;
      const residual = inspected.premise.residual;
      const lowerBound = inspected.lowerBound;
      const countLine = flags
        ? `由${proofRef(premiseNumber)}，${source.side === 'exact' ? '这些未知格中恰有' : '这些未知格中至少有'} ` +
          `${residual} 颗雷；盘面已有 ${flags} 颗旗，所以全盘至少有 ${lowerBound} 颗雷。`
        : `由${proofRef(premiseNumber)}，全盘至少有 ${lowerBound} 颗雷。`;
      const modeLine = inspected.mode === 'snake'
        ? '按 [S]，所有雷必须上下左右连成一片。'
        : '按 [C]，所有雷必须沿上下左右或斜向连成一片。';
      const emptyTitle = plural ? `${region}全为空` : `${region}为空`;
      const conclusion = mergedFill
        ? `所以${region}中没有雷，${emptyTitle}。`
        : `所以${region}中没有雷。`;
      return {
        title: emptyTitle,
        text: [
          countLine,
          modeLine,
          `全盘至少有 ${lowerBound} 颗雷，所以雷所在的这一片至少有 ${lowerBound} 格。`,
          `已知安全格把盘面隔开，${region}所在的这一片只有 ${inspected.componentSize} 格，` +
            `放不下这么多雷。${conclusion}`,
          `这一关系的通用说明见${api.wiki('connected-small-region-empty', '雷连成一片时小片放不下全部雷')}。`,
        ],
      };
    };
  }

  function verifyChainFill(ctx, atomEntry, atom, fillEntry, stepIndex) {
    if (ctx.targetValue !== SAFE || !atom.unknown.includes(ctx.target))
      fail('收尾 count-fill 必须把目标格一起标为空');
    const before = Array.from(atomEntry.after);
    const after = before.slice();
    for (const cell of atom.unknown) {
      if (before[cell] !== UNK) fail('零上界结论中的格在收尾前已不是未知格');
      after[cell] = SAFE;
    }
    verifyFillStep(ctx, {
      before, after, unknown: atom.unknown, claimId: atom.claimId,
    }, fillEntry, stepIndex);
    if (after[ctx.target] !== SAFE) fail('目标格在收尾后仍不是空');
    return after;
  }

  function abstractCount(body, before) {
    const flags = body.cells.filter(cell => before[cell] === MINE).length;
    return {
      cells: body.cells.filter(cell => before[cell] === UNK).sort((a, b) => a - b),
      side: body.side, value: body.value - flags,
    };
  }

  function verifyUniqueFinish(ctx, countFacts, atom, entry) {
    const step = entry.step;
    if (step.kind !== 'operator' || step.op !== UNIQUE_OP ||
        !plain(step.args) || Object.keys(step.args).length !== 1 || step.args.val !== 0 ||
        !Array.isArray(step.children) || step.children.length)
      fail('小片区之后的步骤不是受支持的 bool.unique-intersection 收尾');
    if (!Array.isArray(step.premises) || step.premises.length !== 2 ||
        !Array.isArray(entry.premises) || entry.premises.length !== 2 ||
        !Array.isArray(entry.refs) || entry.refs.length !== 2)
      fail('bool.unique-intersection 收尾必须恰有线索和小片两条前提');

    const before = Array.from(entry.before);
    const ref0 = refOf(step.premises[0], 'prop');
    const ref1 = refOf(step.premises[1], 'prop');
    if (!ref0 || ref0.kind !== 'clue' || !ref1 ||
        !same(ref1, atom.atomRef) ||
        !same(refOf(entry.refs[0], 'prop'), ref0) ||
        !same(refOf(entry.refs[1], 'prop'), ref1))
      fail('bool.unique-intersection 收尾必须先引授权线索，再引刚得到的小片区结论');
    const clue = ctx.clues.find(item => item && item.cell === ref0.cell &&
      (ref0.value === undefined || item.value === ref0.value));
    if (!clue || !Number.isInteger(clue.value))
      fail('bool.unique-intersection 收尾引用了未授权线索');
    const adjacent = ctx.adj[clue.cell] || [];
    const flags = adjacent.filter(cell => before[cell] === MINE).length;
    const whole = {
      cells: adjacent.filter(cell => before[cell] === UNK).sort((a, b) => a - b),
      side: 'exact',
      value: clue.value - flags,
    };
    if (!whole.cells.length || whole.value < 0 || whole.value > whole.cells.length ||
        !plain(entry.premises[0]) || !same(entry.premises[0].ref, step.premises[0]) ||
        !same(entry.premises[0].fact, whole) ||
        (entry.premises[0].prop !== undefined && entry.premises[0].prop !== null))
      fail('bool.unique-intersection 收尾的线索读取记录不符');

    const atomNode = countFacts.get(atom.atomKey);
    const partBody = atomNode?.body;
    const part = partBody && abstractCount(partBody, before);
    if (!part || part.side !== 'max' || part.value !== 0 ||
        part.cells.length !== 1 || !whole.cells.includes(part.cells[0]) ||
        !plain(entry.premises[1]) || !same(entry.premises[1].ref, step.premises[1]) ||
        !same(entry.premises[1].fact, part) ||
        !same(entry.premises[1].prop, { theory: 'count', body: partBody }))
      fail('bool.unique-intersection 收尾没有只使用刚得到的小片区结论');

    const derived = Composition?.uniqueIntersection?.([whole, part], 0);
    if (!derived || derived.common.length !== 1 ||
        !same(derived.common, part.cells) || derived.items.length !== whole.cells.length)
      fail('bool.unique-intersection 收尾未通过公共唯一交集重算');
    if (!Array.isArray(step.claims) || !step.claims.length ||
        !Array.isArray(entry.facts) || entry.facts.length !== step.claims.length)
      fail('bool.unique-intersection 收尾的声明或已发表事实数量无效');
    const derivedAt = new Map(derived.items.map(item => [item.cell, item.val]));
    const claims = [];
    const seenCells = new Set();
    for (let i = 0; i < step.claims.length; i++) {
      const raw = step.claims[i];
      const prop = raw?.prop;
      if (!Number.isSafeInteger(raw?.id) || raw.id < 1 ||
          !plain(prop) || prop.theory !== 'bool' || !plain(prop.body) ||
          !Number.isInteger(prop.body.cell) || ![0, 1].includes(prop.body.val) ||
          seenCells.has(prop.body.cell) || derivedAt.get(prop.body.cell) !== prop.body.val)
        fail('bool.unique-intersection 收尾含有超出唯一交集的格结论');
      seenCells.add(prop.body.cell);
      const fact = entry.facts.find(item => item && item.kind === 'prop' &&
        item.scope === entry.scope && item.id === raw.id);
      if (!fact || !same(fact.content, prop))
        fail('bool.unique-intersection 收尾的已发表事实与声明不符');
      claims.push({ cell: prop.body.cell, val: prop.body.val, id: raw.id, prop });
    }
    const expectedAfter = before.slice();
    for (const item of claims) {
      if (expectedAfter[item.cell] !== UNK)
        fail('bool.unique-intersection 收尾的结论格已不是未知格');
      expectedAfter[item.cell] = item.val;
    }
    if (!same(expectedAfter, entry.after))
      fail('bool.unique-intersection 收尾的重放后状态与结论不符');
    const targetClaim = claims.find(item => item.cell === ctx.target);
    if (!targetClaim || targetClaim.val !== ctx.targetValue)
      fail('bool.unique-intersection 收尾没有推出目标格');
    return { clue: { cell: clue.cell, value: clue.value }, whole, part, derived, claims };
  }

  function uniqueDescribe(atom, unique, atomNumber) {
    return api => {
      const safe = unique.part.cells[0];
      const mines = unique.whole.cells.filter(cell => cell !== safe);
      const fresh = unique.claims.filter(item =>
        !(item.val === SAFE && unique.part.cells.includes(item.cell)));
      const title = (fresh.length ? fresh : unique.claims)
        .map(item => `${api.letter(item.cell)} ${item.val ? '是雷' : '为空'}`)
        .join('，');
      return {
        title,
        text: [
          api.citeCount({ source: api.clue(unique.clue.cell), fact: unique.whole }),
          `由${proofRef(atomNumber)}，${api.group(unique.part.cells)}中没有雷。`,
          mines.length === 1
            ? `所以剩下的${api.letter(mines[0])}是雷。`
            : `所以剩下的${mines.map(api.letter).join('、')}全是雷。`,
        ],
      };
    };
  }

  function renderChain(proof, trace, options = {}) {
    const ctx = traceContext(proof, trace, true);
    const entries = trace.steps;
    for (let i = 0; i < entries.length; i++) {
      const expected = i === 0 ? ctx.initial : entries[i - 1].after;
      if (!same(entries[i].before, expected))
        fail(`第 ${i + 1} 步的重放前状态与上一步不连续`);
    }
    const atomIndices = [];
    for (let i = 0; i < entries.length; i++)
      if (entries[i].step?.op === OP) atomIndices.push(i);
    if (atomIndices.length !== 1) fail('完整 trace 必须恰有一个连通小片步骤');
    const atomIndex = atomIndices[0];
    if (atomIndex < 1 || atomIndex !== entries.length - 2)
      fail('连通小片步骤后必须紧接唯一收尾步骤');
    const finalEntry = entries[atomIndex + 1];
    const finalOp = finalEntry.step.op || finalEntry.step.rule?.type;
    if (![UNIQUE_OP, 'count-fill'].includes(finalOp))
      fail(`不支持的末尾步骤：${finalOp || '未知'}`);
    if (finalOp === UNIQUE_OP && ctx.targetValue !== MINE)
      fail('当前唯一交集收尾只解释目标为雷');
    if (finalOp === 'count-fill' && ctx.targetValue !== SAFE)
      fail('count-fill 收尾只解释目标为空');

    const writer = options.writer || View.createProofWriter(proof);
    let nextNumber = Number.isInteger(options.number) ? options.number : 1;
    const cards = [], items = [], records = [], countFacts = new Map();
    const allFacts = new Map(), referenceNumbers = new Map();
    const dominoRoots = [];

    for (let i = 0; i < atomIndex; i++) {
      const entry = entries[i], step = entry.step;
      const number = nextNumber++;
      if (step.kind === 'bound' && step.rule?.type === 'source') {
        const record = verifySourceStep(ctx, countFacts, entry, i);
        const key = registerChainFact(allFacts, record.fact, entry, i);
        if (countFacts.has(key)) fail('来源步骤重复使用已有计数事实编号');
        record.factRef = key;
        countFacts.set(key, record);
        records.push(record);
        referenceNumbers.set(key, number);
        const card = attachChainMeta(writer.card({
          number, before: Array.from(entry.before), conclusions: [], css: 'pcount-card',
          describe: sourceDescribe(ctx, record),
        }), entry, [i]);
        checkChainCard(card, entries, card.recordIndices);
        cards.push(card);
        items.push({ entry, entries: [entry], analysis: record, card, writer });
        continue;
      }
      if (step.kind === 'bound' && step.rule?.type === 'sum') {
        const record = verifySumStep(ctx, countFacts, entry, i);
        const key = registerChainFact(allFacts, record.fact, entry, i);
        if (countFacts.has(key)) fail('合计步骤重复使用已有计数事实编号');
        record.factRef = key;
        countFacts.set(key, record);
        records.push(record);
        referenceNumbers.set(key, number);
        const card = attachChainMeta(writer.card({
          number, before: Array.from(entry.before), conclusions: [], css: 'pcount-card',
          describe: sumDescribe(record, countFacts),
        }), entry, [i]);
        checkChainCard(card, entries, card.recordIndices);
        cards.push(card);
        items.push({ entry, entries: [entry], analysis: record, card, writer });
        continue;
      }
      if (step.kind === 'operator' && step.op === DOMINO_OP) {
        const cited = ref => {
          const key = scopedKey(ref, 'bound');
          const number = key && referenceNumbers.get(key);
          if (!number) fail('搭档覆盖步骤引用了当前图卡看不到的前置结论');
          return proofRef(number);
        };
        const built = DominoPartnerCoverView.card(proof, entry, {
          number, writer, reference: cited,
        });
        if (!built) fail('搭档覆盖步骤没有被现有 View 接受');
        for (const fact of entry.facts || [])
          registerChainFact(allFacts, fact, entry, i);
        for (const source of built.analysis.sources) {
          const key = scopedKey(source.ref, 'bound');
          if (!key || !countFacts.has(key))
            fail('搭档覆盖步骤使用了当前图卡不可见的计数来源');
          dominoRoots.push(key);
        }
        const card = attachChainMeta(built.card, entry, [i]);
        checkChainCard(card, entries, card.recordIndices);
        cards.push(card);
        items.push({ entry, entries: [entry], analysis: built.analysis, card, writer });
        continue;
      }
      fail(`第 ${i + 1} 步不是本图卡支持的计数来源、合计或搭档覆盖`);
    }

    const atomEntry = entries[atomIndex];
    const atom = inspectChainAtom(ctx, atomEntry, atomIndex, records, countFacts, allFacts);
    const reserved = atom.unknown.length > 1
      ? [{ cells: atom.unknown.slice(), color: 'blue' }] : [];
    const premiseNumber = referenceNumbers.get(atom.premiseNode.factRef);
    if (finalOp === 'count-fill') {
      const after = verifyChainFill(ctx, atomEntry, atom, finalEntry, atomIndex + 1);
      const finalNumber = nextNumber++;
      const finalAnalysisFill = {
        before: Array.from(atomEntry.before), after,
        unknown: atom.unknown, claimId: atom.claimId,
      };
      const finalCard = attachChainMeta(writer.card({
        number: finalNumber,
        before: finalAnalysisFill.before.slice(),
        conclusions: atom.unknown.map(cell => ({ cell, val: SAFE })),
        reserved,
        css: 'pcount-card',
        describe: atomDescribe(atom, premiseNumber, true),
      }), atomEntry, [atomIndex, atomIndex + 1]);
      checkChainCard(finalCard, entries, finalCard.recordIndices);
      if (!same(sorted(finalCard.opts.newCells), atom.unknown))
        fail('零上界与填格合卡必须恰好填入连通片的新空格');
      cards.push(finalCard);
      items.push({
        entry: atomEntry, entries: [atomEntry, finalEntry],
        analysis: finalAnalysisFill, card: finalCard, writer,
      });
    } else {
      const atomNumber = nextNumber++;
      referenceNumbers.set(atom.atomKey, atomNumber);
      const atomCard = attachChainMeta(writer.card({
        number: atomNumber,
        before: Array.from(atomEntry.before),
        conclusions: [],
        reserved,
        css: 'pcount-card',
        describe: atomDescribe(atom, premiseNumber, false),
      }), atomEntry, [atomIndex]);
      checkChainCard(atomCard, entries, atomCard.recordIndices);
      if (atomCard.opts.newCells.size)
        fail('零上界中间结论尚未执行填格，不得提前把格子记成安全');
      if (atom.unknown.length > 1) {
        for (const cell of atom.unknown)
          if (atomCard.opts.regionColors.get(cell) !== 'blue')
            fail('连通小片区没有完整染成蓝区');
      } else if (atomCard.opts.regionColors.size) {
        fail('单格小片区不应染成多格色区');
      }
      cards.push(atomCard);
      items.push({
        entry: atomEntry, entries: [atomEntry],
        analysis: atom.inspected, card: atomCard, writer,
      });

      const finalNumber = nextNumber++;
      const unique = verifyUniqueFinish(ctx, countFacts, atom, finalEntry);
      const finalCard = attachChainMeta(writer.card({
        number: finalNumber,
        before: Array.from(finalEntry.before),
        conclusions: unique.claims,
        css: 'pcount-card',
        describe: uniqueDescribe(atom, unique, atomNumber),
      }), finalEntry, [atomIndex + 1]);
      checkChainCard(finalCard, entries, finalCard.recordIndices);
      if (!same(sorted(finalCard.opts.newCells),
          unique.claims.filter(item => finalEntry.before[item.cell] !== item.val)
            .map(item => item.cell)))
        fail('唯一交集收尾卡没有只标出新确定的格');
      for (const fact of finalEntry.facts || [])
        registerChainFact(allFacts, fact, finalEntry, atomIndex + 1);
      cards.push(finalCard);
      items.push({
        entry: finalEntry, entries: [finalEntry],
        analysis: unique, card: finalCard, writer,
      });
    }

    const used = new Set(), visiting = new Set();
    const walk = key => {
      if (!key || used.has(key)) return;
      if (visiting.has(key)) fail('计数事实依赖链出现循环');
      const node = countFacts.get(key);
      if (!node) fail('后续步骤引用了不可见的计数事实');
      visiting.add(key);
      used.add(key);
      for (const dependency of node.deps || []) walk(dependency);
      visiting.delete(key);
    };
    walk(atom.premiseNode.factRef);
    for (const key of dominoRoots) walk(key);
    walk(atom.atomKey);
    if (records.some(record => !used.has(record.factRef)))
      fail('trace 含有未进入目标推导的计数步骤');
    const covered = cards.flatMap(card => card.recordIndices || []).slice().sort((a, b) => a - b);
    if (covered.length !== entries.length ||
        covered.some((index, i) => index !== i))
      fail('完整链图卡的 recordIndices 必须恰好覆盖全部重放步骤一次');

    const analysis = {
      chain: true,
      N: ctx.N,
      mode: atom.inspected.mode,
      initial: ctx.initial,
      before: Array.from(atomEntry.before),
      after: Array.from(entries.at(-1).after),
      target: ctx.target,
      targetValue: ctx.targetValue,
      unknown: atom.unknown,
      component: atom.inspected.component,
      componentSize: atom.inspected.componentSize,
      flags: atom.inspected.flags,
      lowerBound: atom.inspected.lowerBound,
      premise: atom.inspected.premise,
      premiseBody: atom.premiseNode.body,
      claimId: atom.claimId,
      atomIndex,
      traceSteps: entries.length,
      cardCount: cards.length,
    };
    return {
      analysis, writer, cards, items,
      html: writer.html(proof, cards, options.assumedCells || []),
      text: writer.text(cards),
    };
  }

  function render(proof, trace, options = {}) {
    const proofClaims = Array.isArray(proof?.root?.steps) &&
      proof.root.steps.some(step => step?.op === OP);
    const suppliedClaims = Array.isArray(trace?.steps) &&
      trace.steps.some(entry => entry?.step?.op === OP);
    if (!proofClaims && !suppliedClaims) return null;
    const realTrace = verifyCompleteTrace(proof, trace);
    if (chainNeeded(proof, realTrace))
      return renderChain(proof, realTrace, options);
    const analysis = analyzeReplay(proof, realTrace);
    const writer = options.writer || View.createProofWriter(proof);
    const number = Number.isInteger(options.number) ? options.number : 1;
    const reserved = analysis.unknown.length > 1
      ? [{ cells: analysis.unknown.slice(), color: 'blue' }] : [];
    const card = writer.card({
      number,
      before: analysis.before.slice(),
      conclusions: analysis.unknown.map(cell => ({ cell, val: SAFE })),
      reserved,
      css: 'pcount-card',
      describe: api => cardText(api, analysis),
    });
    card.before = analysis.before.slice();
    card.scope = realTrace.scope || 'root';
    card.role = 'derive';
    card.recordIndices = realTrace.steps.map((_, index) => index);
    checkChainCard(card, realTrace.steps, card.recordIndices);
    checkCard(card, analysis);
    const cards = [card];
    return {
      analysis, writer, cards,
      items: [{ entry: realTrace.steps[analysis.atomIndex], analysis, card, writer }],
      html: writer.html(proof, cards, options.assumedCells || []),
      text: writer.text(cards),
    };
  }

  return Object.freeze({
    OP,
    handles: op => op === OP,
    analyze,
    inspectTrace: analyze,
    render,
    html: (proof, trace, options) => render(proof, trace, options)?.html ?? null,
    text: (proof, trace, options) => render(proof, trace, options)?.text ?? null,
  });
});
