/* Complete, readable [B] line-difference source chains.
 *
 * This module only reads a complete public Certificate replay. It owns no
 * checker, search, registry or dispatch code. The existing B views remain
 * unchanged; the parent can route the admitted chains here.
 */
(function (root, factory) {
  if (typeof module === 'object' && module.exports)
    module.exports = factory(require('./proof_core.js'), require('./proof_view.js'),
      require('./proof_certificate.js'), require('./proof_balance_count_source.js'),
      require('./proof_color_difference.js'));
  else root.HintProofBalanceSourceChainView = factory(root.HintProofCore, root.HintProofView,
    root.HintProofCertificate, root.HintProofBalanceCountSource,
    root.HintProofColorDifference);
})(typeof self !== 'undefined' ? self : this, function (Core, Writer, Certificate, Source, Difference) {
  'use strict';
  const UNK = -1, SAFE = 0, MINE = 1;
  const LINE = 'b.line-difference', FLOOR = 'b.equal-line-floor';
  const UPPER = 'n.difference-upper-bound', COMPARE = 'count.compare';
  const PARITY = 'group-parity.combine', TIGHT = 'group-parity.tight';
  const SOURCE = 'count.source', REMAINDER = 'count.remainder';
  const PROJECT = 'count.project', SUM = 'count.sum';
  const DIFF_IMPLICATION = 'bool.difference-implication', COVER = 'bool.cover';
  const FILL = 'count.fill', DERIVE_FILL = 'count-fill', BOUND_SOURCE = 'source';
  const MIXED = ['multi', 'liar', 'wall', 'cancellation', 'cross', 'p', 'e',
    'snake', 'domino', 'quad', 'triple', 'conn', 'outside'];
  const FAIL_PREFIX = '[B] 完整来源链图卡：';
  const fail = message => { throw new Error(FAIL_PREFIX + message); };
  const strip = text => String(text).replace(/<[^>]*>/g, '');
  const owns = (value, key) => Object.prototype.hasOwnProperty.call(value, key);
  const plain = value => value !== null && typeof value === 'object' &&
    !Array.isArray(value) && Object.getPrototypeOf(value) === Object.prototype;
  const exactKeys = (value, keys) => plain(value) &&
    Reflect.ownKeys(value).length === keys.length &&
    keys.every(key => owns(value, key));
  const fields = (value, keys) => plain(value) &&
    Reflect.ownKeys(value).every(key => typeof key === 'string' && keys.includes(key));
  const empty = value => Array.isArray(value) && value.length === 0;
  const noChildren = value => value === undefined || empty(value);
  const sorted = cells => cells.slice().sort((a, b) => a - b);
  const unique = cells => [...new Set(cells)].sort((a, b) => a - b);
  const exactKind = value => {
    if (Array.isArray(value))
      return Object.getPrototypeOf(value) === Array.prototype ? 'array' : null;
    return Object.getPrototypeOf(value) === Object.prototype ? 'object' : null;
  };
  // Compare exact prototypes, ordered own keys and complete descriptors. This
  // keeps supplied traces to the same strict reading as the P/X/M views:
  // holes, extra or hidden array fields, symbols, exotic objects, -0/0 and
  // descriptor changes cannot collapse to an equal JSON value.
  const same = (a, b) => {
    if (Object.is(a, b)) return true;
    if (a === null || b === null || typeof a !== 'object' || typeof b !== 'object') return false;
    const akind = exactKind(a), bkind = exactKind(b);
    if (!akind || akind !== bkind) return false;
    if (akind === 'array' && a.length !== b.length) return false;
    const ak = Reflect.ownKeys(a), bk = Reflect.ownKeys(b);
    if (ak.length !== bk.length) return false;
    for (let index = 0; index < ak.length; index++) {
      const key = ak[index];
      if (key !== bk[index]) return false;
      const da = Object.getOwnPropertyDescriptor(a, key);
      const db = Object.getOwnPropertyDescriptor(b, key);
      if (!da || !db || da.enumerable !== db.enumerable ||
          da.configurable !== db.configurable) return false;
      const aData = owns(da, 'value'), bData = owns(db, 'value');
      if (aData !== bData) return false;
      if (aData) {
        if (da.writable !== db.writable || !same(da.value, db.value)) return false;
      } else if (da.get !== db.get || da.set !== db.set) {
        return false;
      }
    }
    return true;
  };
  const refKey = ref => JSON.stringify([ref.kind || 'prop', ref.scope, ref.id]);
  const lineRef = line => ({
    kind: line.kind === 'column' || line.kind === 'col' ? 'col' : 'row',
    index: line.index,
  });
  const lineSpec = (N, line) => {
    if (!exactKeys(line, ['kind', 'index']) || !['row', 'column'].includes(line.kind) ||
        !Number.isInteger(line.index) || line.index < 0 || line.index >= N) return null;
    return { kind: line.kind, index: line.index, cells: Source.lineCells(N, line.kind, line.index) };
  };
  const rawName = step => step?.kind === 'operator' ? step.op :
    step?.kind === 'derive' ? step.rule?.type : step?.kind === 'bound' ? step.rule?.type : null;
  const canonical = record => {
    if (record.kind === 'bound' && record.rawOp === BOUND_SOURCE) return 'source';
    if (record.kind === 'derive' && record.rawOp === DERIVE_FILL) return 'fill';
    return ({
      [LINE]: 'line', [UPPER]: 'upper', [SOURCE]: 'source', [FILL]: 'fill',
      [FLOOR]: 'floor', [REMAINDER]: 'remainder', [PROJECT]: 'project', [SUM]: 'sum',
      [PARITY]: 'parity', [TIGHT]: 'tight', [COMPARE]: 'compare',
      [DIFF_IMPLICATION]: 'implication', [COVER]: 'cover',
    })[record.rawOp] || null;
  };
  const PATTERNS = [
    ['line', 'upper', 'fill'],
    ['source', 'line', 'compare', 'upper', 'fill'],
    ['line', 'source', 'compare', 'upper', 'fill'],
    ['line', 'line', 'compare', 'upper', 'fill'],
    ['line', 'parity', 'tight', 'fill'],
    ['source', 'floor', 'fill'],
    ['source', 'line', 'upper', 'remainder', 'fill'],
    ['source', 'line', 'upper', 'project', 'remainder', 'fill'],
    ['source', 'line', 'upper', 'remainder', 'line', 'implication', 'cover'],
    ['source', 'line', 'parity', 'tight', 'compare', 'upper', 'remainder', 'fill'],
    ['source', 'floor', 'floor', 'sum', 'remainder', 'fill'],
  ];
  const PATTERN_IDS = [
    'line-upper-fill', 'source-line-compare-upper-fill',
    'line-source-compare-upper-fill', 'two-lines-compare-upper-fill',
    'line-parity-fill', 'source-floor-fill', 'source-line-remainder-fill',
    'source-line-project-remainder-fill', 'source-remainder-implication-cover',
    'source-line-parity-compare-remainder-fill', 'double-floor-remainder-fill',
  ];
  const PROOF_KEYS = ['version', 'N', 'rows', 'facts', 'clues', 'target', 'root', 'mode',
    'balance', 'total', ...MIXED, 'coloring', 'reach', 'stats', 'verified', 'verifyErrors'];
  const TRACE_KEYS = ['scope', 'version', 'before', 'assumed', 'after', 'imports',
    'assumptions', 'steps', 'finish', 'status', 'target', 'children'];
  const GOAL = { type: 'goal' };

  // Check the raw certificate before replay clones and normalizes it.
  // Reuse the complete L reader's data contract for arrays and descriptors.
  function canonicalData(value, active = new WeakSet()) {
    if (value === null || typeof value !== 'object')
      return typeof value !== 'function' && typeof value !== 'symbol' &&
        !(typeof value === 'number' && Object.is(value, -0));
    const array = Array.isArray(value), keys = Reflect.ownKeys(value);
    if (array ? Object.getPrototypeOf(value) !== Array.prototype : !plain(value)) return false;
    if (active.has(value)) return false;
    if (array && (keys.length !== value.length + 1 ||
        !keys.every(key => key === 'length' || typeof key === 'string' &&
          String(Number(key)) === key && Number(key) >= 0 && Number(key) < value.length))) return false;
    active.add(value);
    const ok = keys.every(key => {
      const descriptor = Object.getOwnPropertyDescriptor(value, key);
      if (typeof key !== 'string' || !owns(descriptor, 'value')) return false;
      if (array && key === 'length')
        return !descriptor.enumerable && !descriptor.configurable && descriptor.writable;
      return descriptor.enumerable && descriptor.configurable && descriptor.writable &&
        canonicalData(descriptor.value, active);
    });
    active.delete(value);
    return ok;
  }

  function checkedTrace(proof, supplied) {
    if (!canonicalData(proof))
      fail('原 proof 的类型、原型、数组字段或属性描述符不符合完整证书');
    const checked = Certificate.verifyProof(structuredClone(proof));
    if (!checked.ok || !checked.trace) fail('Certificate.verifyProof 失败：' +
      (checked.errors || []).join('；'));
    const trace = checked.trace;
    if (supplied !== undefined && !same(supplied, trace))
      fail('supplied trace 与公共重放的完整 trace 不一致');
    return trace;
  }

  function context(proof, trace) {
    if (!fields(proof, PROOF_KEYS) || proof.version !== 2 || proof.mode !== 'direct' ||
        proof.balance !== true || !Number.isInteger(proof.N) || proof.N < 1 ||
        !Core.validRows(proof.N, proof.rows) ||
        !Core.validTarget(proof.target, proof.N * proof.N) ||
        MIXED.some(flag => proof[flag] !== undefined && proof[flag] !== false) ||
        proof.coloring !== undefined && proof.coloring !== 'checker' ||
        proof.reach !== undefined || proof.verified === false ||
        proof.verifyErrors !== undefined && !empty(proof.verifyErrors) ||
        proof.total !== null && proof.total !== undefined &&
          (!Number.isInteger(proof.total) || proof.total < 0 || proof.total > proof.N * proof.N))
      fail('只解释根作用域 v2 [B] 直接证明');
    const n = proof.N * proof.N, initial = Array.from(Core.parseRows(proof.N, proof.rows));
    if (!Array.isArray(proof.facts) || !same(proof.facts, initial) ||
        !Array.isArray(proof.clues) ||
        proof.clues.some(clue => !exactKeys(clue, ['cell', 'value']) ||
          !Number.isInteger(clue.cell) || clue.cell < 0 || clue.cell >= n ||
          !Number.isInteger(clue.value) || clue.value < 0 || clue.value > 8) ||
        Core.clueEvidenceError(proof.N, proof.rows, initial, proof.clues,
          false, false, false, false, false, {}) !== null)
      fail('盘面、目标或授权线索无效');
    const root = proof.root;
    if (!fields(root, ['scope', 'direct', 'imports', 'assumptions', 'steps', 'finish']) ||
        root.scope !== 'root' || root.direct !== true || !empty(root.imports) ||
        !empty(root.assumptions) || !same(root.finish, GOAL) ||
        !Array.isArray(root.steps) || !root.steps.length)
      fail('根证明必须完整、直接且不含导入或假设');
    if (!fields(trace, TRACE_KEYS) || trace.scope !== 'root' || trace.version !== 2 ||
        trace.status !== 'proved' || !empty(trace.imports) || !empty(trace.assumptions) ||
        !noChildren(trace.children) || !same(trace.finish, GOAL) ||
        !same(trace.target, proof.target) || !same(trace.before, initial) ||
        !same(trace.assumed, initial) || !Array.isArray(trace.steps) ||
        trace.steps.length !== root.steps.length || !Array.isArray(trace.after) ||
        trace.after.length !== n || trace.after[proof.target.cell] !== proof.target.value)
      fail('完整重放边界、目标或初始盘面无效');
    if (!same(Certificate.directGoalSteps(trace, proof.target).map(entry => entry.index),
        trace.steps.map((_, index) => index)))
      fail('完整链含有未进入目标证明的多余步骤');
    return {
      N: proof.N, n, balance: true, total: proof.total ?? null, target: proof.target,
      clues: proof.clues, adj: Core.buildAdj(proof.N), initial,
    };
  }

  function addPublished(map, fact, owner) {
    if (!plain(fact) || !Number.isInteger(fact.id) || fact.id < 1 ||
        fact.scope !== 'root' || !['prop', 'bound'].includes(fact.kind))
      fail('公开事实格式无效');
    const key = JSON.stringify([fact.kind, fact.scope, fact.id]);
    if (map.has(key)) fail('重复发表同一事实');
    const prop = fact.kind === 'prop' ? fact.content :
      { theory: 'count', body: JSON.parse(JSON.stringify(fact.content)) };
    if (!plain(prop) || typeof prop.theory !== 'string' || !plain(prop.body))
      fail('公开事实缺少命题正文');
    map.set(key, { kind: fact.kind, scope: fact.scope, id: fact.id,
      prop, body: prop.body, owner });
  }

  function resolvePremise(ctx, entry, index, published) {
    const item = entry.premises[index];
    if (!plain(item) || !plain(item.ref)) fail('前提格式无效');
    const ref = item.ref;
    if (['prop', 'bound'].includes(ref.kind)) {
      if (!exactKeys(ref, ['kind', 'scope', 'id'])) fail('公开前提引用字段无效');
      const owner = published.get(refKey(ref));
      if (!owner || owner.scope !== 'root' || owner.kind !== ref.kind ||
          !Number.isInteger(ref.id) || owner.id !== ref.id)
        fail('前提没有完整的公开来源');
      if (item.prop !== undefined && !same(item.prop, owner.prop))
        fail('前提命题与公开发表不一致');
      if (item.fact !== undefined && item.fact !== null &&
          (owner.prop.theory !== 'count' || !same(item.fact, owner.prop.body)))
        fail('前提计数正文与公开发表不一致');
      return { ref, prop: owner.prop, body: owner.prop.body, owner };
    }
    if (ref.kind === 'clue') {
      if (!exactKeys(ref, ['kind', 'cell', 'value']) ||
          !Number.isInteger(ref.cell) || !Number.isInteger(ref.value))
        fail('线索前提引用字段无效');
      const clues = ctx.clues.filter(clue => clue.cell === ref.cell &&
        (ref.value === undefined || clue.value === ref.value));
      if (clues.length !== 1)
        fail('步骤直接引用了未经授权的线索');
      return { ref, clue: clues[0] };
    }
    if (ref.kind === 'total') {
      if (!exactKeys(ref, ['kind']) || ctx.total === null) fail('步骤直接引用了未经授权的总雷数');
      const flags = entry.before.filter(value => value === MINE).length;
      const cells = entry.before.flatMap((value, cell) => value === UNK ? [cell] : []);
      const expected = { cells, side: 'exact', value: ctx.total - flags };
      if (!plain(item.fact) || !same(item.fact, expected) ||
          item.prop !== undefined && !same(item.prop, { theory: 'count', body: expected }))
        fail('总雷数来源与当前未知格不一致');
      return { ref, total: true, body: expected };
    }
    fail('未支持的前提类型：' + ref.kind);
  }

  function parseRecord(ctx, entry, rootStep, index, published) {
    if (!plain(entry) || !plain(rootStep) || !same(entry.step, rootStep) ||
        entry.index !== index || entry.scope !== 'root' || entry.version !== 2 ||
        !noChildren(entry.children) || !noChildren(rootStep.children) ||
        !Array.isArray(entry.before) || !Array.isArray(entry.after) ||
        entry.before.length !== ctx.n || entry.after.length !== ctx.n ||
        entry.before.some(value => ![UNK, SAFE, MINE].includes(value)) ||
        entry.after.some(value => ![UNK, SAFE, MINE].includes(value)) ||
        !Array.isArray(entry.premises) || !Array.isArray(entry.facts))
      fail('步骤重放字段无效');
    const step = entry.step, rec = {
      index, entry, step, kind: step.kind, rawOp: rawName(step),
      N: ctx.N,
      before: entry.before, after: entry.after,
      premises: [], outputs: [], boolOutputs: [], changes: [],
    };
    if (step.kind === 'operator') {
      if (!exactKeys(step, ['kind', 'op', 'args', 'premises', 'claims', 'children']) ||
          !plain(step.args) || !Array.isArray(step.premises) ||
          !Array.isArray(step.claims) || !step.claims.length ||
          !noChildren(step.children) || entry.premises.length !== step.premises.length ||
          entry.facts.length !== step.claims.length)
        fail('算子步骤格式无效');
      for (let i = 0; i < step.claims.length; i++) {
        const claim = step.claims[i], fact = entry.facts[i];
        if (!exactKeys(claim, ['id', 'prop']) || !Number.isInteger(claim.id) ||
            claim.id < 1 || !fields(claim.prop, ['theory', 'body']) ||
            typeof claim.prop.theory !== 'string' || !plain(claim.prop.body) ||
            fact?.kind !== 'prop' || fact.id !== claim.id || fact.scope !== 'root' ||
            !same(fact.content, claim.prop))
          fail('算子发表事实无效');
        rec.outputs.push(claim);
        if (claim.prop.theory === 'bool') rec.boolOutputs.push(claim.prop.body);
      }
    } else if (step.kind === 'derive') {
      if (!exactKeys(step, ['kind', 'rule', 'conclusions']) ||
          !exactKeys(step.rule, ['type', 'from']) || step.rule.type !== DERIVE_FILL ||
          !plain(step.rule.from) ||
          !Array.isArray(step.conclusions) || !step.conclusions.length ||
          entry.facts.length !== 0 || entry.premises.length !== 1)
        fail('只支持完整 count-fill 派生步骤');
      for (const item of step.conclusions) {
        if (!exactKeys(item, ['cell', 'val']) || !Number.isInteger(item.cell) ||
            item.cell < 0 || item.cell >= ctx.n || ![SAFE, MINE].includes(item.val))
          fail('派生填格结论无效');
        rec.boolOutputs.push(item);
      }
    } else if (step.kind === 'bound') {
      if (!exactKeys(step, ['kind', 'id', 'bound', 'rule']) ||
          !Number.isInteger(step.id) || step.id < 1 ||
          !plain(step.bound) || !exactKeys(step.rule, ['type', 'from']) ||
          step.rule.type !== BOUND_SOURCE || !Array.isArray(step.rule.from) ||
          entry.facts.length !== 1 || entry.facts[0]?.kind !== 'bound')
        fail('只支持授权 total source 的旧式 bound 步骤');
      const fact = entry.facts[0];
      if (fact.id !== step.id || fact.scope !== 'root' || !same(fact.content, step.bound))
        fail('旧式 bound 发表事实无效');
    } else fail('不支持的步骤种类：' + step.kind);

    rec.rawPremises = entry.premises.map((_, i) => resolvePremise(ctx, entry, i, published));
    if (step.kind === 'operator' &&
        !same(step.premises, rec.rawPremises.map(premise => premise.ref)))
      fail('算子前提与完整重放引用不一致');
    if (step.kind === 'derive' &&
        (!rec.rawPremises.length || !same(step.rule.from, rec.rawPremises[0].ref)))
      fail('派生前提与完整重放引用不一致');
    if (step.kind === 'bound' &&
        !same(step.rule.from, rec.rawPremises.map(premise => premise.ref)))
      fail('旧式来源前提与完整重放引用不一致');
    rec.premises = rec.rawPremises;
    if (step.kind === 'operator') {
      for (const fact of entry.facts) addPublished(published, fact, rec);
    } else if (step.kind === 'bound') addPublished(published, entry.facts[0], rec);
    if (step.kind === 'bound') {
      const owner = published.get(JSON.stringify(['bound', 'root', step.id]));
      rec.outputs = [{ id: step.id, prop: owner.prop }];
    }

    const expected = entry.before.slice();
    for (const item of rec.boolOutputs) {
      if (!exactKeys(item, ['cell', 'val']) || ![SAFE, MINE].includes(item.val) ||
          expected[item.cell] !== UNK && expected[item.cell] !== item.val)
        fail('填格结论与当前盘面冲突');
      expected[item.cell] = item.val;
    }
    if (!same(expected, entry.after)) fail('步骤 after 与公开结论不一致');
    rec.changes = entry.after.flatMap((value, cell) =>
      value !== entry.before[cell] ? [{ cell, val: value }] : []);
    rec.op = canonical(rec);
    if (!rec.op) fail('尚不解释这个 [B] 原子步骤：' + (rec.rawOp || rec.kind));
    return rec;
  }

  function normalizeColorDifference(body, before, ctx) {
    const normalized = Difference.normalizeColorDifference(body, { st: before }, ctx);
    if (!normalized || normalized.side !== 'exact') return null;
    const fixedPositive = normalized.positive.filter(cell => before[cell] === MINE).length;
    const fixedNegative = normalized.negative.filter(cell => before[cell] === MINE).length;
    const positive = normalized.positive.filter(cell => before[cell] === UNK);
    const negative = normalized.negative.filter(cell => before[cell] === UNK);
    const value = normalized.value - fixedPositive + fixedNegative;
    if (!positive.length && !negative.length ||
        value < -negative.length || value > positive.length) return null;
    return { positive, negative, side: 'exact', value };
  }

  function factBody(premise) {
    const prop = premise?.prop;
    if (prop?.theory !== 'count' || !plain(prop.body)) return null;
    return prop.body;
  }

  function checkLine(ctx, rec) {
    if (rec.rawOp !== LINE || rec.entry.facts.length !== 1 || rec.premises.length !== 0 ||
        !exactKeys(rec.step.args, ['a', 'b']) ||
        rec.outputs[0].prop.theory !== 'color-difference')
      fail('b.line-difference 参数或前提无效');
    const info = Source.analyze(ctx, { st: rec.before }, rec.step.args);
    const body = normalizeColorDifference(rec.outputs[0].prop.body, rec.before, ctx);
    if (!info || !body || body.value !== info.value ||
        !same(body.positive, info.positive) || !same(body.negative, info.negative))
      fail('b.line-difference 与当前行列状态不符');
    const sharedSet = new Set(info.shared);
    rec.semantics = {
      info, relation: body,
      flagsA: info.A.cells.filter(cell => !sharedSet.has(cell) && rec.before[cell] === MINE).length,
      flagsB: info.B.cells.filter(cell => !sharedSet.has(cell) && rec.before[cell] === MINE).length,
      shared: info.shared.slice(),
    };
  }

  function checkUpper(ctx, rec) {
    if (rec.rawOp !== UPPER || rec.premises.length !== 1 || !exactKeys(rec.step.args, []) ||
        rec.outputs.length !== 1 || rec.outputs[0].prop.theory !== 'count')
      fail('n.difference-upper-bound 参数或前提无效');
    const premise = rec.premises[0];
    if (premise.prop?.theory !== 'color-difference')
      fail('上界前提不是颜色比较');
    const rawRelation = Difference.normalizeColorDifference(premise.body, { st: rec.before }, ctx);
    const relation = normalizeColorDifference(premise.body, rec.before, ctx);
    const bound = rec.outputs[0].prop.body;
    if (!rawRelation?.positive || rawRelation.side !== 'exact' || !relation ||
        !exactKeys(bound, ['cells', 'side', 'value']) || bound.side !== 'max' ||
        !Array.isArray(bound.cells) || !bound.cells.length)
      fail('上界前提必须是明确的颜色比较');
    const candidates = Difference.derivedUpperBounds(rawRelation, rec.before);
    if (!candidates.some(item => same(item.cells, sorted(bound.cells)) &&
        item.value === bound.value))
      fail('普通计数上界不是该比较的直接结论');
    const cells = sorted(bound.cells);
    const on = same(cells, relation.positive) ? 'positive' :
      same(cells, relation.negative) ? 'negative' : null;
    if (!on) fail('上界没有落在比较的任一侧');
    rec.semantics = { relation, bound: { cells, side: 'max', value: bound.value }, on };
  }

  function checkSource(ctx, rec) {
    if (rec.rawOp === SOURCE && rec.kind === 'operator') {
      if (!exactKeys(rec.step.args, []) || rec.premises.length !== 1 ||
          rec.premises[0].clue === undefined || rec.outputs.length !== 1 ||
          rec.outputs[0].prop.theory !== 'count')
        fail('count.source 参数或前提无效');
      const clue = rec.premises[0].clue;
      if (rec.before[clue.cell] !== SAFE) fail('线索格必须保持已知空格');
      const cells = sorted(ctx.adj[clue.cell].filter(cell => rec.before[cell] === UNK));
      const flags = ctx.adj[clue.cell].filter(cell => rec.before[cell] === MINE).length;
      const value = clue.value - flags;
      const body = rec.outputs[0].prop.body;
      if (!exactKeys(body, ['cells', 'side', 'value']) || body.side !== 'exact' ||
          !same(body.cells, cells) || body.value !== value ||
          !cells.length || value < 0 || value > cells.length)
        fail('普通线索来源与当前八邻不一致');
      rec.semantics = { kind: 'clue', clue, cells, value, flags,
        fact: { cells, side: 'exact', value } };
      return;
    }
    if (rec.rawOp === BOUND_SOURCE && rec.kind === 'bound') {
      if (rec.premises.length !== 1 || rec.premises[0].total !== true ||
          rec.step.rule.from.length !== 1 || !same(rec.step.rule.from, [{ kind: 'total' }]))
        fail('旧式 source bound 必须直接读取授权总数');
      const body = rec.outputs[0].prop.body;
      const cells = rec.before.flatMap((value, cell) => value === UNK ? [cell] : []);
      const flags = rec.before.filter(value => value === MINE).length;
      const value = ctx.total - flags;
      if (!exactKeys(body, ['cells', 'side', 'value']) || body.side !== 'exact' ||
          !same(body.cells, cells) || body.value !== value || !cells.length ||
          value < 0 || value > cells.length)
        fail('授权总数来源与当前盘面不一致');
      rec.semantics = { kind: 'total', cells, value, flags,
        fact: { cells, side: 'exact', value } };
      return;
    }
    fail('来源步骤格式不属于本视图');
  }

  function checkProject(rec) {
    if (rec.rawOp !== PROJECT || rec.premises.length !== 1 ||
        !exactKeys(rec.step.args, []) || rec.outputs.length !== 1 ||
        rec.outputs[0].prop.theory !== 'count') fail('count.project 参数或前提无效');
    const whole = factBody(rec.premises[0]);
    const result = rec.outputs[0].prop.body;
    if (!whole || !exactKeys(whole, ['cells', 'side', 'value']) ||
        !exactKeys(result, ['cells', 'side', 'value']) || whole.side === 'min' ||
        result.side !== 'max' || !same(result.cells, sorted(result.cells)) ||
        !result.cells.length || result.cells.some(cell => !whole.cells.includes(cell)) ||
        result.value !== Math.min(result.cells.length, whole.value))
      fail('count.project 只能取已知最多雷数格组的子集');
    rec.semantics = { whole, result };
  }

  function checkRemainder(rec) {
    if (rec.rawOp !== REMAINDER || rec.premises.length !== 2 ||
        !exactKeys(rec.step.args, []) || rec.outputs.length !== 1 ||
        rec.outputs[0].prop.theory !== 'count') fail('count.remainder 参数或前提无效');
    const base = factBody(rec.premises[0]), part = factBody(rec.premises[1]);
    const result = rec.outputs[0].prop.body;
    if (!base || !part || !exactKeys(base, ['cells', 'side', 'value']) ||
        !exactKeys(part, ['cells', 'side', 'value']) ||
        !exactKeys(result, ['cells', 'side', 'value']) || result.side !== 'min' ||
        !['exact', 'min'].includes(base.side) || !['exact', 'max'].includes(part.side) ||
        result.value !== base.value - part.value || result.value < 0 ||
        result.value > result.cells.length ||
        new Set([...part.cells, ...result.cells]).size !== base.cells.length ||
        !same(sorted([...part.cells, ...result.cells]), sorted(base.cells)) ||
        part.cells.some(cell => result.cells.includes(cell)))
      fail('count.remainder 必须直接去掉一个互不重叠的已知上限组');
    rec.semantics = { base, part, result };
  }

  function checkSum(rec) {
    if (rec.rawOp !== SUM || rec.premises.length < 2 ||
        !exactKeys(rec.step.args, []) || rec.outputs.length !== 1 ||
        rec.outputs[0].prop.theory !== 'count') fail('count.sum 参数或前提无效');
    const parts = rec.premises.map(factBody), result = rec.outputs[0].prop.body;
    if (parts.some(part => !part || !exactKeys(part, ['cells', 'side', 'value']) ||
          !['exact', 'min'].includes(part.side)) ||
        !exactKeys(result, ['cells', 'side', 'value']) || result.side !== 'min')
      fail('只解释多条下界相加得到的下界');
    const cells = parts.flatMap(part => part.cells);
    if (new Set(cells).size !== cells.length || !same(sorted(cells), sorted(result.cells)) ||
        result.value !== parts.reduce((sum, part) => sum + part.value, 0))
      fail('count.sum 格组不互不重叠或雷数不一致');
    rec.semantics = { parts, result };
  }

  function checkFloor(ctx, rec) {
    if (rec.rawOp !== FLOOR || rec.premises.length !== 1 ||
        !exactKeys(rec.step.args, ['cover', 'line']) ||
        !Array.isArray(rec.step.args.cover) || rec.step.args.cover.length < 2 ||
        rec.outputs.length !== 1 || rec.outputs[0].prop.theory !== 'count')
      fail('b.equal-line-floor 参数或前提无效');
    const premise = factBody(rec.premises[0]);
    const cover = rec.step.args.cover.map(line => lineSpec(ctx.N, line));
    const target = lineSpec(ctx.N, rec.step.args.line);
    const result = rec.outputs[0].prop.body;
    if (!premise || !exactKeys(premise, ['cells', 'side', 'value']) ||
        !['exact', 'min'].includes(premise.side) || premise.value < 1 ||
        cover.some(line => !line) || !target ||
        cover.some(line => line.kind !== cover[0].kind) ||
        new Set(cover.map(line => line.index)).size !== cover.length ||
        new Set(premise.cells).size !== premise.cells.length ||
        premise.cells.some(cell => !cover.some(line => line.cells.includes(cell))) ||
        cover.some(line => !premise.cells.some(cell => line.cells.includes(cell))))
      fail('同线地板的前提格组没有被所选同向整线完整覆盖');
    const floor = Math.ceil(premise.value / cover.length);
    const flags = target.cells.filter(cell => rec.before[cell] === MINE).length;
    const unknown = sorted(target.cells.filter(cell => rec.before[cell] === UNK));
    const value = floor - flags;
    if (floor < 1 || !unknown.length || value < 1 || value > unknown.length ||
        !exactKeys(result, ['cells', 'side', 'value']) || result.side !== 'min' ||
        !same(result.cells, unknown) || result.value !== value)
      fail('同线地板的逐线下界与当前目标整线不一致');
    rec.semantics = { premise, cover, target, floor, flags, unknown, value,
      result: { cells: unknown, side: 'min', value } };
  }

  function checkCompare(ctx, rec) {
    if (rec.rawOp !== COMPARE || rec.premises.length !== 2 ||
        !exactKeys(rec.step.args, ['signs']) ||
        !Array.isArray(rec.step.args.signs) || rec.step.args.signs.length !== 2 ||
        rec.step.args.signs.some(sign => sign !== 1 && sign !== -1) ||
        rec.outputs.length !== 1 || rec.outputs[0].prop.theory !== 'color-difference')
      fail('只解释两条来源的一次比较');
    const maps = [], relations = [];
    for (let i = 0; i < 2; i++) {
      const premise = rec.premises[i], prop = premise.prop, sign = rec.step.args.signs[i];
      let relation = null;
      if (prop?.theory === 'count') {
        const body = prop.body;
        if (!exactKeys(body, ['cells', 'side', 'value']) || body.side !== 'exact') return fail('比较中的计数来源必须明确');
        const flags = body.cells.filter(cell => rec.before[cell] === MINE).length;
        const positive = sorted(body.cells.filter(cell => rec.before[cell] === UNK));
        const value = body.value - flags;
        if (value < 0 || value > positive.length ||
            !positive.length && value !== 0)
          fail('比较中的计数来源与当前盘面不一致');
        relation = { positive, negative: [], value };
      } else if (prop?.theory === 'color-difference') {
        relation = normalizeColorDifference(prop.body, rec.before, ctx);
      }
      if (!relation) fail('比较前提没有可核对的明确雷数关系');
      const directed = sign === 1 ? relation : {
        positive: relation.negative, negative: relation.positive, value: -relation.value,
      };
      const map = new Map();
      for (const cell of directed.positive) map.set(cell, (map.get(cell) || 0) + 1);
      for (const cell of directed.negative) map.set(cell, (map.get(cell) || 0) - 1);
      maps.push(map);
      relations.push(directed);
    }
    const weights = new Map();
    for (const map of maps) for (const [cell, weight] of map)
      weights.set(cell, (weights.get(cell) || 0) + weight);
    if ([...weights.values()].some(weight => weight < -1 || weight > 1))
      fail('比较后的同一格权重超出一次');
    const positive = [...weights].filter(([, weight]) => weight === 1).map(([cell]) => cell).sort((a, b) => a - b);
    const negative = [...weights].filter(([, weight]) => weight === -1).map(([cell]) => cell).sort((a, b) => a - b);
    const common = [...weights].filter(([cell, weight]) => weight === 0 &&
      maps.every(map => map.has(cell))).map(([cell]) => cell).sort((a, b) => a - b);
    const value = relations.reduce((sum, relation) => sum + relation.value, 0);
    const result = normalizeColorDifference(rec.outputs[0].prop.body, rec.before, ctx);
    if (!common.length || !result ||
        result.value !== value || !same(result.positive, positive) ||
        !same(result.negative, negative))
      fail('count.compare 没有给出两个前提去掉共同格后的直接关系');
    rec.semantics = { orders: rec.premises.map(item => item.prop),
      relations, common, result };
  }

  function paritySource(prop, before) {
    if (prop?.theory === 'count') {
      const body = prop.body;
      if (!exactKeys(body, ['cells', 'side', 'value']) || body.side !== 'exact')
        return null;
      const flags = body.cells.filter(cell => before[cell] === MINE).length;
      const cells = sorted(body.cells.filter(cell => before[cell] === UNK));
      return { cells, value: (body.value - flags) & 1, kind: 'count' };
    }
    if (prop?.theory === 'color-difference') {
      const body = Difference.normalizeColorDifference(prop.body, { st: before });
      if (!body || body.side !== 'exact') return null;
      const fixedPositive = body.positive.filter(cell => before[cell] === MINE).length;
      const fixedNegative = body.negative.filter(cell => before[cell] === MINE).length;
      const cells = sorted([
        ...body.positive.filter(cell => before[cell] === UNK),
        ...body.negative.filter(cell => before[cell] === UNK),
      ]);
      return { cells, value: (body.value - fixedPositive + fixedNegative) & 1,
        kind: 'difference', relation: normalizeColorDifference(prop.body, before, { n: before.length }) };
    }
    return null;
  }

  function checkParity(ctx, rec) {
    if (rec.rawOp !== PARITY || !exactKeys(rec.step.args, ['clues']) ||
        !Array.isArray(rec.step.args.clues) || rec.step.args.clues.length ||
        ![1, 2].includes(rec.premises.length) || rec.outputs.length !== 1 ||
        rec.outputs[0].prop.theory !== 'group-parity')
      fail('只解释由公开计数或行差得到的组奇偶');
    const inputs = rec.premises.map(item => paritySource(item.prop, rec.before));
    if (inputs.some(input => !input)) fail('奇偶前提不是明确计数');
    const cells = new Set();
    let value = 0;
    for (const input of inputs) {
      value ^= input.value;
      for (const cell of input.cells) {
        if (cells.has(cell)) cells.delete(cell); else cells.add(cell);
      }
    }
    const result = rec.outputs[0].prop.body;
    if (!exactKeys(result, ['cells', 'value']) ||
        !same(result.cells, sorted([...cells])) || result.value !== value ||
        ![0, 1].includes(result.value))
      fail('组奇偶结果与公开前提的对称差不符');
    rec.semantics = { inputs, result: { cells: sorted([...cells]), value } };
  }

  function checkTight(rec) {
    if (rec.rawOp !== TIGHT || rec.premises.length !== 1 ||
        !exactKeys(rec.step.args, []) || rec.outputs.length !== 1 ||
        rec.outputs[0].prop.theory !== 'count') fail('只解释单组奇偶的紧界步骤');
    if (rec.premises[0].prop?.theory !== 'group-parity')
      fail('紧界前提不是组奇偶');
    const parity = rec.premises[0].prop.body;
    const result = rec.outputs[0].prop.body;
    if (!exactKeys(parity, ['cells', 'value']) ||
        !Array.isArray(parity.cells) || !parity.cells.length ||
        ![0, 1].includes(parity.value) ||
        !exactKeys(result, ['cells', 'side', 'value']) || result.side !== 'exact' ||
        !same(result.cells, parity.cells))
      fail('紧界前提不是一组明确奇偶');
    const high = parity.cells.length;
    const first = (parity.value - 0) & 1;
    const last = high - ((high - parity.value) & 1);
    if (first !== last || result.value !== first)
      fail('格数和奇偶没有给出唯一整数雷数');
    rec.semantics = { parity: { cells: parity.cells.slice(), value: parity.value },
      result: { cells: result.cells.slice(), side: 'exact', value: first } };
  }

  function checkImplication(rec) {
    if (rec.rawOp !== DIFF_IMPLICATION || rec.premises.length !== 1 ||
        !exactKeys(rec.step.args, []) || !rec.outputs.length ||
        rec.outputs.some(claim => claim.prop.theory !== 'implication'))
      fail('只解释等雷数关系产生的具体条件结论');
    if (rec.premises[0].prop?.theory !== 'color-difference')
      fail('条件结论前提不是等雷数关系');
    const relation = normalizeColorDifference(rec.premises[0].body, rec.before, {
      n: rec.before.length,
    });
    if (!relation || relation.value !== 0 || relation.positive.length !== 1 ||
        !relation.negative.length) fail('条件结论不是单格与另一组的等雷数关系');
    const target = relation.positive[0];
    const expected = relation.negative.map(cell =>
      ({ when: { cell, val: MINE }, then: { cell: target, val: MINE } }));
    if (rec.outputs.length !== expected.length ||
        rec.outputs.some((claim, i) => !same(claim.prop.body, expected[i])))
      fail('条件结论没有逐格对应等雷数关系');
    rec.semantics = { relation, target, implications: expected };
  }

  function checkCover(rec) {
    if (rec.rawOp !== COVER || rec.premises.length < 2 ||
        !exactKeys(rec.step.args, []) || rec.outputs.length !== 1 ||
        rec.outputs[0].prop.theory !== 'bool' ||
        rec.outputs[0].prop.body.val !== MINE)
      fail('只解释由已证至少一雷与具体条件结论直接覆盖目标');
    const floor = factBody(rec.premises[0]);
    const target = rec.outputs[0].prop.body.cell;
    if (!floor || !exactKeys(floor, ['cells', 'side', 'value']) ||
        !['exact', 'min'].includes(floor.side) || floor.value < 1 ||
        floor.cells.some(cell => rec.before[cell] !== UNK))
      fail('覆盖前提必须是当前未知格上的正下界');
    const implications = rec.premises.slice(1).map(item => item.prop);
    if (implications.some(prop => prop?.theory !== 'implication' ||
        prop.body.when.val !== MINE || prop.body.then.cell !== target ||
        prop.body.then.val !== MINE || !floor.cells.includes(prop.body.when.cell)))
      fail('覆盖条件没有逐格推出同一目标格是雷');
    if (floor.cells.some(cell => !implications.some(prop => prop.body.when.cell === cell)))
      fail('正下界格组尚有没有推出目标的格子');
    rec.semantics = { floor, target, implications };
  }

  function checkFill(rec) {
    if (![FILL, DERIVE_FILL].includes(rec.rawOp) || rec.premises.length !== 1 ||
        !rec.boolOutputs.length) fail('填格步骤格式无效');
    if (rec.rawOp === FILL && !exactKeys(rec.step.args, [])) fail('count.fill 不接受参数');
    if (rec.premises[0].prop?.theory !== 'count')
      fail('填格前提不是计数结论');
    const body = rec.premises[0].body;
    if (!body || !exactKeys(body, ['cells', 'side', 'value']) ||
        !Array.isArray(body.cells) || !body.cells.length)
      fail('填格前提不是明确计数');
    const flags = body.cells.filter(cell => rec.before[cell] === MINE).length;
    const unknown = sorted(body.cells.filter(cell => rec.before[cell] === UNK));
    const remaining = body.value - flags;
    const val = body.side !== 'min' && remaining === 0 ? SAFE :
      body.side !== 'max' && remaining === unknown.length ? MINE : null;
    const expected = val === null ? null : unknown.map(cell => ({ cell, val }));
    if (!expected || !expected.length || !same(rec.boolOutputs, expected))
      fail('填格前提没有把格组全部确定为雷或空');
    rec.semantics = { fact: body, cells: unknown, val };
  }

  function inspectTrace(proof, trace) {
    const ctx = context(proof, trace), published = new Map(), records = [];
    let before = ctx.initial;
    for (let index = 0; index < trace.steps.length; index++) {
      const entry = trace.steps[index];
      if (!same(entry.before, before)) fail('步骤的完整盘面时序不连续');
      const record = parseRecord(ctx, entry, proof.root.steps[index], index, published);
      if (record.rawOp === LINE) checkLine(ctx, record);
      else if (record.rawOp === UPPER) checkUpper(ctx, record);
      else if ([SOURCE, BOUND_SOURCE].includes(record.rawOp)) checkSource(ctx, record);
      else if (record.rawOp === PROJECT) checkProject(record);
      else if (record.rawOp === REMAINDER) checkRemainder(record);
      else if (record.rawOp === SUM) checkSum(record);
      else if (record.rawOp === FLOOR) checkFloor(ctx, record);
      else if (record.rawOp === COMPARE) checkCompare(ctx, record);
      else if (record.rawOp === PARITY) checkParity(ctx, record);
      else if (record.rawOp === TIGHT) checkTight(record);
      else if (record.rawOp === DIFF_IMPLICATION) checkImplication(record);
      else if (record.rawOp === COVER) checkCover(record);
      else if ([FILL, DERIVE_FILL].includes(record.rawOp)) checkFill(record);
      else fail('尚不解释原子步骤：' + record.rawOp);
      records.push(record);
      before = entry.after;
    }
    if (!same(before, trace.after)) fail('最后一步 after 与完整重放终点不一致');
    const sequence = records.map(record => record.op);
    const patternIndex = PATTERNS.findIndex(pattern => same(pattern, sequence));
    if (patternIndex < 0) {
      const compares = sequence.filter(op => op === 'compare').length;
      fail(compares >= 2 ?
        '多次 count.compare 相消网络需要额外的组关系账本，本轮保留未解' :
        '完整链不属于已核对的可读来源族：' + sequence.join(' → '));
    }
    return { proof, trace, ctx, records, pattern: PATTERN_IDS[patternIndex],
      patternIndex, cardCount: 0 };
  }

  function inspect(proof, supplied) {
    return inspectTrace(proof, checkedTrace(proof, supplied));
  }

  function boardLine(api, N, line) {
    const token = api.boardLine(lineRef(line));
    if (line.kind === 'row') {
      if (line.index === 0) return `最上面的${token}`;
      if (line.index === N - 1) return `最下面的${token}`;
      return `从上往下第 ${line.index + 1} 个${token}`;
    }
    if (line.index === 0) return `最左边的${token}`;
    if (line.index === N - 1) return `最右边的${token}`;
    return `从左往右第 ${line.index + 1} 个${token}`;
  }

  function groupRef(api, cells) {
    if (!Array.isArray(cells) || !cells.length) return '空区域';
    return cells.length === 1 ? api.letter(cells[0]) : api.group(cells);
  }

  function factTail(fact) {
    const count = fact.cells.length;
    if (fact.side !== 'min' && fact.value === 0)
      return count === 1 ? '为空' : '全为空';
    if (fact.side !== 'max' && fact.value === count)
      return count === 1 ? '是雷' : '全是雷';
    if (fact.side === 'exact') return `恰有 ${fact.value} 颗雷`;
    return fact.side === 'min' ? `至少有 ${fact.value} 颗雷` : `至多有 ${fact.value} 颗雷`;
  }

  function countStatement(api, fact) {
    return groupRef(api, fact.cells) + factTail(fact);
  }

  function conclusionState(api, cells, val) {
    const group = groupRef(api, cells);
    if (cells.length === 1) return group + (val ? '是雷' : '为空');
    return group + (val ? '全是雷' : '全为空');
  }

  function conclusionTitle(api, changes) {
    const cells = unique(changes.map(item => item.cell));
    if (changes.every(item => item.val === changes[0].val))
      return conclusionState(api, cells, changes[0].val);
    return cells.map(cell => {
      const val = changes.find(item => item.cell === cell).val;
      return conclusionState(api, [cell], val);
    }).join('、');
  }

  function countTitle(api, fact) {
    return countStatement(api, fact);
  }

  function relationSentence(api, positive, negative, value) {
    if (!positive.length && !negative.length) fail('比较关系两侧同时为空');
    if (!positive.length)
      return countStatement(api, { cells: negative, side: 'exact', value: -value });
    if (!negative.length)
      return countStatement(api, { cells: positive, side: 'exact', value });
    const p = groupRef(api, positive), n = groupRef(api, negative);
    if (value === 0) return `${p}与${n}的雷数相同`;
    return value > 0 ?
      `${p}比${n}多 ${value} 颗雷` :
      `${n}比${p}多 ${-value} 颗雷`;
  }

  function sourceSentence(api, source) {
    if (source.kind === 'clue') {
      const clue = api.clue(source.clue.cell), cells = groupRef(api, source.cells);
      const tail = factTail({ cells: source.cells, side: 'exact', value: source.value });
      return source.flags ?
        `${clue}周围已有 ${source.flags} 颗旗，剩下的未翻开邻格${cells}${tail}。` :
        `${clue}看到的未翻开邻格${cells}${tail}。`;
    }
    const cells = groupRef(api, source.cells);
    const tail = factTail({ cells: source.cells, side: 'exact', value: source.value });
    return `已授权的总雷数说明，当前未翻开的${cells}${tail}。`;
  }

  function lineSentence(api, record) {
    const a = boardLine(api, record.N, record.step.args.a);
    const b = boardLine(api, record.N, record.step.args.b);
    const { relation, flagsA, flagsB, shared } = record.semantics;
    const lines = [`[B]说明${a}与${b}都有同样多的雷。`];
    if (shared.length)
      lines.push('两线的共同格同时算在两边里，先一起撇开，只看两线独有的格。');
    else
      lines.push('这两条线没有共同格，直接看各自剩下的格。');
    const sideA = shared.length ? `${a}独有部分` : a;
    const sideB = shared.length ? `${b}独有部分` : b;
    const flagText = count => count ? `已有 ${count} 颗旗` : '没有旗';
    lines.push(`${sideA}${flagText(flagsA)}，${sideB}${flagText(flagsB)}。`);
    if (flagsA === flagsB) {
      lines.push('两边已有的旗一样多。');
    } else if (flagsA < flagsB) {
      lines.push(`${a}的旗比${b}少 ${flagsB - flagsA} 颗。`);
    } else {
      lines.push(`${b}的旗比${a}少 ${flagsA - flagsB} 颗。`);
    }
    const left = relation.positive.length ? groupRef(api, relation.positive) : '没有余下未知格';
    const right = relation.negative.length ? groupRef(api, relation.negative) : '没有余下未知格';
    if (relation.positive.length && relation.negative.length)
      lines.push(`${sideA}剩下的未知格是${left}，${sideB}剩下的未知格是${right}。`);
    else if (relation.positive.length)
      lines.push(`${sideA}剩下的未知格是${left}，${sideB}已经没有剩下的未知格。`);
    else
      lines.push(`${sideA}已经没有剩下的未知格，${sideB}剩下的未知格是${right}。`);
    if (!relation.negative.length && relation.positive.length) {
      const reason = flagsA === flagsB ?
        '从相同的总雷数里去掉同样多的旗后，余下未知格里的雷数也应相同' :
        `从相同的总雷数里去掉各自的旗后，旗少的${a}在余下未知格里要多出 ${Math.abs(flagsB - flagsA)} 颗雷`;
      lines.push(`${reason}；另一边没有剩下未知格，雷数只能是 0，所以` +
        `${countStatement(api, { cells: relation.positive, side: 'exact', value: relation.value })}。`);
    } else if (!relation.positive.length && relation.negative.length) {
      const reason = flagsA === flagsB ?
        '从相同的总雷数里去掉同样多的旗后，余下未知格里的雷数也应相同' :
        `从相同的总雷数里去掉各自的旗后，旗少的${b}在余下未知格里要多出 ${Math.abs(flagsB - flagsA)} 颗雷`;
      lines.push(`${reason}；另一边没有剩下未知格，雷数只能是 0，所以` +
        `${countStatement(api, { cells: relation.negative, side: 'exact', value: -relation.value })}。`);
    } else {
      lines.push(`从相同的总雷数里去掉各自的旗后，${relationSentence(api,
        relation.positive, relation.negative, relation.value)}。`);
    }
    return lines.join('');
  }

  function upperSentence(api, record) {
    const { relation, bound, on } = record.semantics;
    const other = on === 'positive' ? relation.negative : relation.positive;
    const target = groupRef(api, bound.cells);
    if (!other.length) return null;
    const otherRef = groupRef(api, other);
    const otherText = other.length === 1 ?
      `只剩${otherRef}，即使它是雷也只有 1 颗` :
      `剩${otherRef}这 ${other.length} 格，就算全放雷也只有 ${other.length} 颗`;
    const limit = bound.value === 0 ?
      `最多放 0 颗雷，也就是${conclusionState(api, bound.cells, 0)}` :
      `至多有 ${bound.value} 颗雷`;
    return `另一侧${otherText}，所以${target}${limit}。`;
  }

  function projectSentence(api, record) {
    const { whole, result } = record.semantics;
    return `前面的上限只限制${groupRef(api, whole.cells)}，` +
      `而${groupRef(api, result.cells)}是其中一部分，所以${countStatement(api, result)}。`;
  }

  function remainderSentence(api, record) {
    const { base, part, result } = record.semantics;
    const remaining = groupRef(api, result.cells);
    const remainingCells = result.cells.length === 1 ?
      `${remaining}这一格` : `${remaining}这 ${result.cells.length} 格`;
    const lower = result.cells.length === 1 ?
      '这一格至少要有 1 颗雷' : `这 ${result.cells.length} 格里至少要有 ${result.value} 颗雷`;
    return `${countStatement(api, base)}；其中${countStatement(api, part)}。` +
      `对照前面的总数和${groupRef(api, part.cells)}的上限，去掉${groupRef(api, part.cells)}后，` +
      `原格组里只剩${remainingCells}，${lower}，所以${countStatement(api, result)}。`;
  }

  function sumSentence(api, record) {
    const { parts, result } = record.semantics;
    return `${parts.map(part => countStatement(api, part)).join('；')}。` +
      `这些部分没有重合，合起来得到${countStatement(api, result)}。`;
  }

  function floorSentence(api, record, previous) {
    const a = record.semantics;
    const word = a.cover[0].kind === 'row' ? '横行' : '竖列';
    const names = a.cover.map(line => boardLine(api, record.N, line));
    const covered = names.length === 1 ? names[0] :
      names.slice(0, -1).join('、') + '和' + names.at(-1);
    const base = a.floor - 1, ceiling = a.cover.length * base;
    const upper = base === 0 ?
      `这 ${a.cover.length} 条${word}每条都没有雷合起来只有 0 颗` :
      base === 1 ?
        `这 ${a.cover.length} 条${word}每条一雷合起来只有 ${ceiling} 颗` :
        `这 ${a.cover.length} 条${word}每条至多 ${base} 颗合起来至多 ${ceiling} 颗`;
    const known = a.premise.side === 'exact' ?
      `这些格已经有 ${a.premise.value} 颗雷` : `这些格已经有至少 ${a.premise.value} 颗雷`;
    const rule = '[B]要求' +
      api.wiki('b-equal-line-floor', '所有横行、竖列的雷数相同');
    const targetWord = a.target.kind === 'row' ? '横行' : '竖列';
    const targetLine = boardLine(api, record.N, a.target);
    const flags = a.flags ? `这条${targetWord}上已有 ${a.flags} 颗旗` : `这条${targetWord}上没有旗`;
    const targetUnknown = groupRef(api, a.unknown);
    let targetText;
    if (a.unknown.length === 1) {
      targetText = `${targetLine}也至少有 ${a.floor} 颗雷；${flags}，` +
        `还没翻开的只有${targetUnknown}，所以${targetUnknown}是雷。`;
    } else {
      targetText = `${targetLine}也至少有 ${a.floor} 颗雷；${flags}。` +
        `这条${targetWord}上还没翻开的只有${targetUnknown}这 ${a.unknown.length} 格，` +
        `至少还要放 ${a.value} 颗雷` +
        (a.value === a.unknown.length ? `，所以${targetUnknown}全是雷。` : '。');
    }
    if (previous && same(previous.premise, a.premise) && same(previous.cover, a.cover) &&
        previous.floor === a.floor) {
      const previousCovered = previous.cover.map(line => boardLine(api, record.N, line));
      const prior = previousCovered.length === 1 ? previousCovered[0] :
        previousCovered.slice(0, -1).join('、') + '和' + previousCovered.at(-1);
      return `前面已经由${rule}这一条得出这 ${a.cover.length} 条${word}（${prior}）` +
        `每条至少有 ${a.floor} 颗雷。${targetText}`;
    }
    return `${rule}。这些格全部落在这 ${a.cover.length} 条${word}里：${covered}。` +
      `${upper}，${known}，所以每条${word}至少要有 ${a.floor} 颗雷。${targetText}`;
  }

  function compareSentence(api, record) {
    const { relations, common, result } = record.semantics;
    const first = relationSentence(api, relations[0].positive, relations[0].negative, relations[0].value);
    const second = relationSentence(api, relations[1].positive, relations[1].negative, relations[1].value);
    const final = relationSentence(api, result.positive, result.negative, result.value);
    return `第一处关系是${first}；第二处关系是${second}。` +
      `两处的共同格是${groupRef(api, common)}，共同格在两边各算一次，可以一起去掉；` +
      `只看两处独有的格，得到${final}。`;
  }

  function paritySentence(api, record) {
    const { inputs, result } = record.semantics;
    const sentences = [];
    for (const input of inputs) {
      const name = groupRef(api, input.cells), word = input.value ? '奇数' : '偶数';
      if (input.cells.length === 1) {
        sentences.push(input.kind === 'count' ?
          `${name}${input.value ? '是雷' : '为空'}，按奇偶看是${word}颗。` :
          `由两条线的同数关系，只留下${name}，它的雷数按奇偶看是${word}。`);
      } else {
        sentences.push(input.kind === 'count' ?
          `由线索计数，${name}的雷数是${word}。` :
          `由两条线的同数关系，${name}的雷数是${word}。`);
      }
    }
    if (inputs.length > 1) {
      const common = unique(inputs.flatMap(input => input.cells)
        .filter(cell => inputs.every(input => input.cells.includes(cell))));
      if (common.length) sentences.push(`两处的共同格是${groupRef(api, common)}，` +
        `同一格被数两次不改变奇偶，可以一起去掉。`);
      sentences.push(`只看留下的格，${groupRef(api, result.cells)}的雷数是${result.value ? '奇数' : '偶数'}。`);
    }
    return sentences.join('');
  }

  function tightSentence(api, record) {
    const { parity, result } = record.semantics;
    const word = parity.value ? '奇数' : '偶数';
    if (result.cells.length === 1) {
      return `这一格只能放 0 颗或 1 颗雷；符合${word}的是${result.value ? '雷' : '空'}，` +
        `所以${conclusionState(api, result.cells, result.value)}。`;
    }
    return `这 ${result.cells.length} 格里符合${word}的雷数只有 ${result.value} 颗，` +
      `所以${countStatement(api, result)}。`;
  }

  function parityTightSentence(api, parityRecord, tightRecord) {
    return paritySentence(api, parityRecord) + tightSentence(api, tightRecord);
  }

  function coverSentence(api, record) {
    const target = api.letter(record.semantics.target);
    const floorCells = record.semantics.floor.cells;
    const group = groupRef(api, floorCells);
    const floor = countStatement(api, record.semantics.floor);
    return `${floor}；${target}与${group}的雷数相同，${group}有雷时${target}也必须是雷，` +
      `所以${target}是雷。`;
  }

  function makeCards(proof, analysis, options) {
    const writer = options.writer || Writer.createProofWriter(proof);
    const records = analysis.records, cards = [], items = [], numbers = new Map();
    let number = Number.isInteger(options.number) ? options.number : 1;
    const add = (group, title, write, reserved = []) => {
      const last = group.at(-1), changes = last.changes;
      const card = writer.card({
        number: number++, before: group[0].entry.before.slice(), conclusions: changes,
        reserved,
        describe: api => {
          const heading = title(api);
          const text = write(api);
          return { title: heading, text: Array.isArray(text) ? text.filter(Boolean) : text };
        },
        css: 'pcount-card pbalance-source-chain',
      });
      card.title = card.title.replace(/绿框 (?=<b>)/g, '');
      card.text = card.text.replace(/绿框 (?=<b>)/g, '');
      card.before = group[0].entry.before.slice();
      card.scope = 'root';
      card.role = 'derive';
      card.recordIndices = group.map(record => record.index);
      if (!same(card.after, last.entry.after))
        fail('图卡 after 与最后一个原子的公开重放不一致');
      if (/名额|容量|枚举|联立|反证|分类|假设|坐标|矛盾|份雷|计数扣减|容纳|地板|交点|非交点|绿框 [A-Z]|共有 1 格|只有 1 格|[A-Z]中|[A-Z]里|因此|前面的比较已经确定|上限步骤写成|奇偶步骤|紧界步骤|条件步骤|最多只能数到|比这更多|同雷数的整线不能单独多放雷|如果每条|undefined|NaN|[+−≤≥]|\u0001|\u0002/.test(
        strip(card.title + card.text)))
        fail('图卡含有未解释的方法、长算式或内部记号');
      if (card.references.singles.some(cell => card.before[cell] === MINE))
        fail('已知旗必须保持原生旗，不能改画成字母');
      const letters = [...card.opts.letters.values()];
      if (new Set(letters).size !== letters.length)
        fail('同一张卡不能给不同格重复字母');
      for (const referenced of card.references.groups)
        if (referenced.length > 1 &&
            referenced.some(cell => !card.opts.regionColors.has(cell) &&
              !card.references.singles.includes(cell)))
          fail('多格区域没有完整着色：' + referenced.join(','));
      const wantedLines = new Set();
      const wantLine = line => wantedLines.add(JSON.stringify(lineRef(line)));
      for (const record of group) {
        if (record.op === 'line') {
          wantLine(record.step.args.a);
          wantLine(record.step.args.b);
        }
        if (record.op === 'floor') {
          record.semantics.cover.forEach(wantLine);
          wantLine(record.semantics.target);
        }
        for (const premise of record.premises)
          if (premise.ref.kind === 'clue' &&
              (!card.references.clues.includes(premise.ref.cell) ||
               !card.opts.clueBadges.has(premise.ref.cell)))
            fail('线索没有显示对应序号');
      }
      const actualLines = new Set(card.references.boardLines.map(line => JSON.stringify(lineRef(line))));
      for (const line of wantedLines)
        if (!actualLines.has(line)) fail('原生整行整列框没有完整画出');
      group.forEach(record => numbers.set(record.index, card.number));
      cards.push(card);
      items.push({ records: group, entries: group.map(record => record.entry), card, writer });
    };
    const byPattern = analysis.pattern;
    const [r0, r1, r2, r3, r4, r5, r6, r7] = records;
    if (byPattern === 'line-upper-fill') {
      add(records, api => conclusionTitle(api, r2.changes), api => [
        lineSentence(api, r0),
      ]);
    } else if (byPattern === 'source-line-compare-upper-fill' ||
        byPattern === 'line-source-compare-upper-fill') {
      const source = byPattern.startsWith('source') ? r0 : r1;
      const line = byPattern.startsWith('source') ? r1 : r0;
      add(records, api => conclusionTitle(api, r4.changes), api => [
        sourceSentence(api, source.semantics), lineSentence(api, line),
        compareSentence(api, r2), upperSentence(api, r3),
      ]);
    } else if (byPattern === 'two-lines-compare-upper-fill') {
      add(records, api => conclusionTitle(api, r4.changes), api => [
        lineSentence(api, r0), lineSentence(api, r1), compareSentence(api, r2),
        upperSentence(api, r3),
      ]);
    } else if (byPattern === 'line-parity-fill') {
      add(records, api => conclusionTitle(api, r3.changes), api => [
        lineSentence(api, r0),
      ]);
    } else if (byPattern === 'source-floor-fill') {
      add(records, api => conclusionTitle(api, r2.changes), api => [
        sourceSentence(api, r0.semantics), floorSentence(api, r1),
      ]);
    } else if (byPattern === 'source-line-remainder-fill') {
      add([r0, r1, r2], api => countTitle(api, r2.semantics.bound), api => [
        sourceSentence(api, r0.semantics), lineSentence(api, r1), upperSentence(api, r2),
      ]);
      add([r3, r4], api => conclusionTitle(api, r4.changes), api => [
        remainderSentence(api, r3),
      ]);
    } else if (byPattern === 'source-line-project-remainder-fill') {
      const reserved = [
        { cells: r3.semantics.result.cells.slice(), color: 'blue' },
        { cells: r4.semantics.result.cells.slice(), color: 'orange' },
      ];
      add([r0, r1, r2, r3], api => countTitle(api, r3.semantics.result), api => [
        sourceSentence(api, r0.semantics), lineSentence(api, r1),
        upperSentence(api, r2), projectSentence(api, r3),
      ], reserved);
      add([r4, r5], api => conclusionTitle(api, r5.changes), api => [
        remainderSentence(api, r4),
      ], reserved);
    } else if (byPattern === 'source-remainder-implication-cover') {
      add([r0, r1, r2, r3], api => countTitle(api, r3.semantics.result), api => [
        sourceSentence(api, r0.semantics), lineSentence(api, r1),
        upperSentence(api, r2), remainderSentence(api, r3),
      ]);
      add([r4, r5, r6], api => conclusionTitle(api, r6.changes), api => [
        lineSentence(api, r4), coverSentence(api, r6),
      ]);
    } else if (byPattern === 'source-line-parity-compare-remainder-fill') {
      add([r0, r1, r2, r3], api => countTitle(api, r3.semantics.result), api => [
        sourceSentence(api, r0.semantics), lineSentence(api, r1),
        parityTightSentence(api, r2, r3),
      ]);
      add([r4, r5, r6, r7], api => conclusionTitle(api, r7.changes), api => [
        compareSentence(api, r4), upperSentence(api, r5),
        remainderSentence(api, r6),
      ]);
    } else if (byPattern === 'double-floor-remainder-fill') {
      add([r0, r1, r2, r3], api => countTitle(api, r3.semantics.result), api => [
        sourceSentence(api, r0.semantics), floorSentence(api, r1),
        floorSentence(api, r2, r1.semantics), sumSentence(api, r3),
      ]);
      add([r4, r5], api => conclusionTitle(api, r5.changes), api => [
        remainderSentence(api, r4),
      ]);
    } else fail('未配置这个完整链的图卡写法：' + byPattern);
    if (!same(cards.flatMap(card => card.recordIndices), records.map(record => record.index)))
      fail('每个原子步骤必须按时序恰好覆盖一次');
    analysis.cardCount = cards.length;
    return { writer, cards, items };
  }

  function render(proof, supplied, options = {}) {
    const trace = checkedTrace(proof, supplied);
    const isCandidate = proof?.balance === true && trace.steps.some(entry =>
      [LINE, FLOOR].includes(rawName(entry.step)));
    if (!isCandidate) return null;
    const analysis = inspectTrace(proof, trace);
    const built = makeCards(proof, analysis, options);
    return { analysis, writer: built.writer, cards: built.cards, items: built.items,
      html: built.writer.html(proof, built.cards, options.assumedCells || []),
      text: built.writer.text(built.cards) };
  }

  function classify(proof, supplied) {
    const trace = checkedTrace(proof, supplied);
    const chain = trace.steps.map(entry => rawName(entry.step));
    const candidate = proof?.balance === true &&
      chain.some(op => op === LINE || op === FLOOR);
    if (!candidate) return {
      status: 'not-applicable', classification: 'not-applicable',
      chain, cardCount: null, cards: [],
      reason: '完整链不含 b.line-difference 或 b.equal-line-floor',
    };
    try {
      const analysis = inspectTrace(proof, trace);
      const built = makeCards(proof, analysis, {});
      return {
        status: 'accepted', classification: analysis.pattern,
        chain, cardCount: built.cards.length,
        cards: built.cards.map(card => ({
          number: card.number,
          recordIndices: card.recordIndices.slice(),
        })),
        reason: null,
      };
    } catch (error) {
      const reason = String(error?.message || error)
        .replace(/^\[B\] 完整来源链图卡：/, '');
      const classification =
        reason === '多次 count.compare 相消网络需要额外的组关系账本，本轮保留未解'
          ? 'unsupported-multi-compare-ledger' :
          reason === 'count.compare 没有给出两个前提去掉共同格后的直接关系'
            ? 'unsupported-arithmetic-compare-step' : null;
      if (!classification) throw error;
      return {
        status: 'unsupported', classification, chain,
        cardCount: null, cards: [], reason,
      };
    }
  }

  return Object.freeze({
    handles: op => op === LINE || op === FLOOR,
    inspect, analyze: inspect, inspectTrace: inspect, render, classify,
    html: (proof, trace, options) => render(proof, trace, options)?.html ?? null,
    text: (proof, trace, options) => render(proof, trace, options)?.text ?? null,
  });
});
