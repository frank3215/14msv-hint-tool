/* Strict, complete reader for a single checked bool.unique-intersection step.
 *
 * Supported proof shape:
 *   root(no imports/assumptions/children)
 *     -> one bool.unique-intersection step
 *        with direct authorized total/clue facts only
 *
 * The adapter owns no search or mathematics. It checks raw descriptors before
 * cloning, replays the complete certificate, compares the supplied trace field
 * for field, independently rebuilds every premise/read and every conclusion,
 * and renders all published claims exactly once in order.
 */
(function (root, factory) {
  if (typeof module === 'object' && module.exports)
    module.exports = factory(require('./proof_core.js'), require('./proof_view.js'),
      require('./proof_certificate.js'), require('./proof_composition.js'),
      require('./proof_cross_count_source.js'));
  else root.HintProofUniqueIntersectionChainView = factory(root.HintProofCore,
    root.HintProofView, root.HintProofCertificate, root.HintProofComposition,
    root.HintProofCrossCountSource);
})(typeof self !== 'undefined' ? self : this, function (Core, View, Certificate, Composition, CrossCountSource) {
  'use strict';

  const { UNK, SAFE, MINE } = Core;
  const OP = 'bool.unique-intersection';
  const TRACE_FIELDS = [
    'scope', 'version', 'before', 'imports', 'assumptions', 'assumed',
    'steps', 'finish', 'status', 'target', 'after',
  ];
  const ENTRY_FIELDS = [
    'index', 'step', 'scope', 'version', 'before', 'after', 'premises', 'reads',
    'refs', 'facts', 'provider', 'variant', 'trust', 'children',
  ];
  const ROOT_FIELDS = ['scope', 'imports', 'assumptions', 'direct', 'steps', 'finish'];
  const STEP_FIELDS = ['kind', 'op', 'args', 'premises', 'claims', 'children'];
  const CLAIM_FIELDS = ['id', 'prop'];
  const PROP_FIELDS = ['theory', 'body'];
  const BODY_FIELDS = ['cell', 'val'];
  const FACT_FIELDS = ['cells', 'side', 'value'];
  const PROOF_FIELDS = new Set([
    'version', 'mode', 'N', 'rows', 'facts', 'clues', 'conn', 'outside', 'quad',
    'triple', 'multi', 'liar', 'wall', 'domino', 'cancellation', 'coloring',
    'cross', 'reach', 'total', 'target', 'root', 'selection', 'stats',
    'verified', 'verifyErrors', 'p', 'e', 'snake', 'balance',
  ]);
  const RULE_FLAGS = [
    'conn', 'outside', 'quad', 'triple', 'multi', 'liar', 'wall', 'domino',
    'cancellation', 'cross', 'p', 'e', 'snake', 'balance',
  ];
  const EVIDENCE_RULES = ['conn', 'outside', 'quad', 'triple', 'domino', 'snake', 'balance'];
  const BANNED = /名额|容量|扣除|扣去|扣减|份雷|联名|枚举|反证|分类|假设|联立|计数扣减|undefined|NaN|bool\.unique-intersection|绿框|坐标|如果|若|一个雷|\u0001|\u0002/;
  const ARITHMETIC = /\d\s*[+\-−=]\s*\d/;
  const fail = message => { throw new Error('唯一交集图卡：' + message); };
  const owns = (value, key) => Object.prototype.hasOwnProperty.call(value, key);
  const plain = value => value !== null && typeof value === 'object' &&
    !Array.isArray(value) && Object.getPrototypeOf(value) === Object.prototype;
  const fields = (value, keys) => plain(value) &&
    Reflect.ownKeys(value).every(key => typeof key === 'string' && keys.includes(key));
  const exactFields = (value, keys) => plain(value) &&
    Reflect.ownKeys(value).length === keys.length &&
    keys.every(key => owns(value, key));
  const sorted = cells => Array.from(cells).sort((a, b) => a - b);
  const uniqueSorted = cells => [...new Set(cells)].sort((a, b) => a - b);
  const sameCells = (a, b) => Array.isArray(a) && Array.isArray(b) &&
    a.length === b.length && a.every((cell, index) => cell === b[index]);
  const validCell = (cell, n) => Number.isInteger(cell) && cell >= 0 && cell < n;

  function canonicalData(value, active = new WeakSet()) {
    if (value === null) return true;
    if (typeof value === 'string' || typeof value === 'boolean') return true;
    if (typeof value === 'number') return Number.isFinite(value) && !Object.is(value, -0);
    if (typeof value !== 'object') return false;
    const array = Array.isArray(value), keys = Reflect.ownKeys(value);
    if (array ? Object.getPrototypeOf(value) !== Array.prototype : !plain(value))
      return false;
    if (active.has(value)) return false;
    if (array && (keys.length !== value.length + 1 ||
        !keys.every(key => key === 'length' || typeof key === 'string' &&
          String(Number(key)) === key && Number(key) >= 0 &&
          Number(key) < value.length)))
      return false;
    active.add(value);
    const ok = keys.every(key => {
      const descriptor = Object.getOwnPropertyDescriptor(value, key);
      if (typeof key !== 'string' || !descriptor || !owns(descriptor, 'value'))
        return false;
      if (array && key === 'length')
        return !descriptor.enumerable && !descriptor.configurable && descriptor.writable;
      return descriptor.enumerable && descriptor.configurable && descriptor.writable &&
        canonicalData(descriptor.value, active);
    });
    active.delete(value);
    return ok;
  }

  function sameTyped(a, b) {
    if (!ArrayBuffer.isView(a) || !ArrayBuffer.isView(b) ||
        Object.getPrototypeOf(a) !== Object.getPrototypeOf(b))
      return false;
    const prototype = Object.getPrototypeOf(a);
    if (prototype.constructor !== Object.getPrototypeOf(b).constructor) return false;
    const dataView = prototype === DataView.prototype;
    const length = dataView ? 0 : a.length;
    if (!dataView && a.length !== b.length) return false;
    const ak = Reflect.ownKeys(a), bk = Reflect.ownKeys(b);
    if (ak.length !== bk.length || ak.length !== length) return false;
    for (let index = 0; index < length; index++) {
      const key = String(index), da = Object.getOwnPropertyDescriptor(a, key);
      const db = Object.getOwnPropertyDescriptor(b, key);
      if (ak[index] !== key || bk[index] !== key || !da || !db ||
          typeof key !== 'string' || !owns(da, 'value') || !owns(db, 'value') ||
          !da.enumerable || !da.configurable || !da.writable ||
          !db.enumerable || !db.configurable || !db.writable ||
          !Object.is(da.value, db.value))
        return false;
    }
    if (!dataView) return true;
    if (a.byteLength !== b.byteLength || a.byteOffset !== b.byteOffset) return false;
    const left = new Uint8Array(a.buffer, a.byteOffset, a.byteLength);
    const right = new Uint8Array(b.buffer, b.byteOffset, b.byteLength);
    return left.every((value, index) => Object.is(value, right[index]));
  }

  function sameOwnFields(a, b, active) {
    if (active.has(a)) return active.get(a) === b;
    active.set(a, b);
    const ak = Reflect.ownKeys(a), bk = Reflect.ownKeys(b);
    if (ak.length !== bk.length) return false;
    for (let index = 0; index < ak.length; index++) {
      const key = ak[index];
      if (typeof key !== 'string' || key !== bk[index]) return false;
      const da = Object.getOwnPropertyDescriptor(a, key);
      const db = Object.getOwnPropertyDescriptor(b, key);
      if (!da || !db || !owns(da, 'value') || !owns(db, 'value') ||
          da.enumerable !== db.enumerable ||
          da.configurable !== db.configurable ||
          da.writable !== db.writable ||
          !sameValue(da.value, db.value, active))
        return false;
    }
    return true;
  }

  function sameValue(a, b, active) {
    if (Object.is(a, b)) return true;
    if (a === null || b === null || typeof a !== 'object' || typeof b !== 'object')
      return false;
    if (ArrayBuffer.isView(a) || ArrayBuffer.isView(b))
      return sameTyped(a, b);
    if (Array.isArray(a) || Array.isArray(b)) {
      if (!Array.isArray(a) || !Array.isArray(b) ||
          Object.getPrototypeOf(a) !== Array.prototype ||
          Object.getPrototypeOf(b) !== Array.prototype ||
          a.length !== b.length) return false;
      return sameOwnFields(a, b, active);
    }
    if (!plain(a) || !plain(b)) return false;
    return sameOwnFields(a, b, active);
  }

  function same(a, b) {
    return sameValue(a, b, new WeakMap());
  }

  function validState(value, n, label) {
    if (!Array.isArray(value) || value.length !== n ||
        value.some(item => item !== UNK && item !== SAFE && item !== MINE))
      fail(label + '不是完整盘面状态');
    return value.slice();
  }

  function looksLikeProof(proof) {
    const steps = proof?.root?.steps;
    return Array.isArray(steps) && steps.some(step =>
      plain(step) && step.kind === 'operator' && step.op === OP);
  }

  function normalizeRows(rows) {
    return Array.isArray(rows) ? rows.map(String) :
      typeof rows === 'string' ? rows.trim().split(/\r?\n/) : [];
  }

  function validateInputBinding(candidate, input, options = {}) {
    if (!input || typeof input !== 'object' || Array.isArray(input))
      fail('实际 Audit 输入不是有效对象');
    const crossProof = candidate.cross === true;
    const n = candidate.N * candidate.N;
    const rows = normalizeRows(input.rows);
    const inputN = Number.isInteger(input.N) ? input.N : rows.length;
    if (inputN !== candidate.N)
      fail('证明尺寸与实际 Audit 输入不一致');
    if (!same(rows, candidate.rows))
      fail('证明盘面与实际 Audit 输入不一致');
    if (!input.target || typeof input.target !== 'object' ||
        input.target.cell !== candidate.target.cell ||
        input.target.value !== candidate.target.value)
      fail('证明目标与实际 Audit 输入不一致');
    if (!Array.isArray(input.evidence))
      fail('实际 Audit 输入缺少最小 evidence');
    if (crossProof) {
      if (candidate.reach !== 2)
        fail('证明线索范围不是 X 十字 reach 2');
      if (input.cross !== true)
        fail('实际 Audit 输入未启用证明使用的 cross 规则');
      if (input.reach !== 2)
        fail('实际 Audit 输入的线索范围与证明不一致');
      if (owns(input, 'coloring') && input.coloring !== 'checker')
        fail('实际 Audit 输入改变了数字读法');
    }

    const evidenceClues = new Map(), evidenceTotals = [], evidenceKinds = new Set();
    for (const item of input.evidence) {
      if (!plain(item) || typeof item.kind !== 'string')
        fail('实际 Audit 输入的 evidence 项无效');
      if (item.kind === 'clue') {
        if (crossProof &&
            (!exactFields(item, ['kind', 'cell', 'value', 'cross', 'reach']) ||
              item.cross !== true || item.reach !== 2))
          fail('实际 Audit 输入的 X 线索 evidence 格式或范围无效');
        if (!validCell(item.cell, n) || !Number.isInteger(item.value) ||
            item.value < 0)
          fail('实际 Audit 输入的线索 evidence 无效');
        if (evidenceClues.has(item.cell))
          fail(evidenceClues.get(item.cell) === item.value
            ? '实际 Audit 输入含重复线索 evidence'
            : '实际 Audit 输入的 evidence 含冲突线索');
        evidenceClues.set(item.cell, crossProof
          ? { value: item.value, cross: item.cross, reach: item.reach }
          : item.value);
        for (const key of RULE_FLAGS)
          if (item[key] === true) evidenceKinds.add(key);
      } else if (item.kind === 'total') {
        if (crossProof)
          fail('实际 Audit 输入的 X 线索 evidence 不得夹带总雷数');
        if (!Number.isInteger(item.value) || item.value < 0)
          fail('实际 Audit 输入的 total evidence 无效');
        evidenceTotals.push(item.value);
      } else if (RULE_FLAGS.includes(item.kind)) {
        if (crossProof)
          fail('实际 Audit 输入的 X 线索 evidence 不得夹带额外规则证据');
        evidenceKinds.add(item.kind);
      } else {
        fail('实际 Audit 输入含未支持的 evidence 类型：' + item.kind);
      }
    }
    if (new Set(evidenceTotals).size > 1)
      fail('实际 Audit 输入含冲突总雷数');
    if (evidenceTotals.length > 1)
      fail('实际 Audit 输入含重复总雷数');
    if (candidate.clues.length !== evidenceClues.size ||
        candidate.clues.some(clue => {
          const evidence = evidenceClues.get(clue.cell);
          return crossProof
            ? !evidence || evidence.value !== clue.value ||
              evidence.cross !== clue.cross || evidence.reach !== clue.reach
            : evidence !== clue.value;
        }))
      fail('证明授权线索与实际 Audit 输入最小 evidence 不一致');

    const evidenceTotal = evidenceTotals.length === 1 ? evidenceTotals[0] : null;
    const inputHasTotal = owns(input, 'total') &&
      input.total !== null && input.total !== undefined;
    if (inputHasTotal && (!Number.isInteger(input.total) || input.total < 0))
      fail('实际 Audit 输入总雷数无效');
    if (inputHasTotal && evidenceTotal !== null && input.total !== evidenceTotal)
      fail('实际 Audit 输入总雷数与最小 evidence 冲突');
    if (candidate.total !== null) {
      if (evidenceTotal === null)
        fail('证明使用了实际 Audit 输入最小 evidence 外的总雷数');
      if (candidate.total !== evidenceTotal)
        fail('证明总雷数与实际 Audit 输入不一致');
      if (inputHasTotal && candidate.total !== input.total)
        fail('证明总雷数与实际 Audit 输入不一致');
    } else if (evidenceTotal !== null || inputHasTotal) {
      fail('实际 Audit 输入含证明未使用的总雷数');
    }

    const proofRules = new Set(RULE_FLAGS.filter(name => candidate[name] === true));
    const inputRules = new Set(RULE_FLAGS.filter(name => input[name] === true));
    const evidenceRuleKinds = new Set([...evidenceKinds].filter(name => RULE_FLAGS.includes(name)));
    for (const name of RULE_FLAGS) {
      const hasInputFlag = owns(input, name) &&
        input[name] !== undefined && input[name] !== null;
      if (hasInputFlag && typeof input[name] !== 'boolean')
        fail('实际 Audit 输入的规则标记无效：' + name);
      const proofOn = proofRules.has(name), inputOn = inputRules.has(name);
      const evidenceOn = evidenceRuleKinds.has(name);
      if (!proofOn && inputOn)
        fail('实际 Audit 输入启用了证明未使用的规则：' + name);
      if (!proofOn && evidenceOn)
        fail('实际 Audit 输入 evidence 启用了证明未使用的规则：' + name);
      if (!proofOn) continue;
      if (hasInputFlag && input[name] === false)
        fail('实际 Audit 输入规则标记与 evidence/证明冲突：' + name);
      if (EVIDENCE_RULES.includes(name)) {
        if (!evidenceOn)
          fail('证明启用了实际 Audit 输入 evidence 未允许的规则：' + name);
      } else if (!evidenceOn && !inputOn) {
        fail('证明启用了实际 Audit 输入未设置的规则：' + name);
      }
    }
  }

  function expectedTitle(conclusions, letters) {
    return conclusions.map(item => {
      const label = letters.get(item.cell);
      if (!label) fail('结论格缺少图卡字母');
      return item.val === MINE ? `${label}是雷` : `${label}为空`;
    }).join('，');
  }

  function validateClaimShape(claim, index, n) {
    if (!exactFields(claim, CLAIM_FIELDS) || claim.id !== index + 1 ||
        !exactFields(claim.prop, PROP_FIELDS) || claim.prop.theory !== 'bool' ||
        !exactFields(claim.prop.body, BODY_FIELDS) ||
        !validCell(claim.prop.body.cell, n) ||
        (claim.prop.body.val !== SAFE && claim.prop.body.val !== MINE))
      fail('步骤 claims 的编号、命题或格值不符合完整原子结论');
  }

  function validateReplay(candidate, trace) {
    if (!candidate || candidate.version !== 2 || candidate.mode !== 'direct')
      fail('只接受 v2 direct 单算子直接证明');
    if (!fields(candidate, [...PROOF_FIELDS]) ||
        Reflect.ownKeys(candidate).some(key => typeof key !== 'string' ||
          !PROOF_FIELDS.has(key)))
      fail('proof 含有未支持的顶层字段');
    if (!Number.isInteger(candidate.N) || candidate.N < 1 ||
        !Core.validRows(candidate.N, candidate.rows, false))
      fail('盘面尺寸或行编码无效');
    const N = candidate.N, n = N * N;
    for (const name of RULE_FLAGS)
      if (owns(candidate, name) && candidate[name] !== false)
        fail('完整单算子证明不得启用其他规则：' + name);
    if (owns(candidate, 'coloring') && candidate.coloring !== 'checker')
      fail('完整单算子证明不得改变数字读法');
    if (owns(candidate, 'reach') && candidate.reach !== 2)
      fail('完整单算子证明不得使用扩展线索范围');
    if (owns(candidate, 'verified') && candidate.verified !== true)
      fail('proof 自报的 verified 元数据无效');
    if (owns(candidate, 'verifyErrors') &&
        (!Array.isArray(candidate.verifyErrors) || candidate.verifyErrors.length))
      fail('proof 自报的 verifyErrors 元数据无效');
    if (owns(candidate, 'stats') && !plain(candidate.stats))
      fail('proof.stats 元数据不是普通对象');
    if (owns(candidate, 'selection') && !plain(candidate.selection))
      fail('proof.selection 元数据不是普通对象');
    const initial = Array.from(Core.parseRows(N, candidate.rows, false));
    if (!Array.isArray(candidate.facts) || !same(candidate.facts, initial))
      fail('proof.facts 与盘面已知事实不符');
    if (!exactFields(candidate.target, ['cell', 'value']) ||
        !Core.validTarget(candidate.target, n) ||
        initial[candidate.target.cell] !== UNK)
      fail('证明目标不是盘面中的未定格');
    if (!owns(candidate, 'total') ||
        candidate.total !== null &&
          (!Number.isInteger(candidate.total) || candidate.total < 0 || candidate.total > n))
      fail('证明总雷数元数据无效');
    if (!Array.isArray(candidate.clues))
      fail('证明缺少授权数字线索列表');
    const seenClues = new Set();
    for (const clue of candidate.clues) {
      if (!exactFields(clue, ['cell', 'value']) || !validCell(clue.cell, n) ||
          seenClues.has(clue.cell))
        fail('授权数字线索格式无效或重复');
      seenClues.add(clue.cell);
    }
    if (Core.clueEvidenceError(N, candidate.rows, initial, candidate.clues,
      false, false, false, false, false))
      fail('授权数字线索与盘面读数不符');

    const root = candidate.root;
    if (!exactFields(root, ROOT_FIELDS) || root.scope !== 'root' ||
        root.direct !== true || !same(root.finish, { type: 'goal' }))
      fail('根节点必须是 root 作用域的闭合直接目标');
    if (!Array.isArray(root.imports) || root.imports.length ||
        !Array.isArray(root.assumptions) || root.assumptions.length)
      fail('根节点不得含导入或假设');
    if (!Array.isArray(root.steps) || root.steps.length !== 1)
      fail('完整单算子范围要求根节点恰有一个步骤');
    const step = root.steps[0];
    if (!exactFields(step, STEP_FIELDS) || step.kind !== 'operator' || step.op !== OP)
      fail('根步骤不是单独的 bool.unique-intersection');
    if (!exactFields(step.args, ['val']) ||
        (step.args.val !== SAFE && step.args.val !== MINE))
      fail('唯一交集参数 val 必须是 0 或 1');
    if (!Array.isArray(step.children) || step.children.length)
      fail('唯一交集步骤不得含子证明');
    if (!Array.isArray(step.premises) || step.premises.length < 2)
      fail('唯一交集至少需要整体事实和一个局部事实');
    if (!Array.isArray(step.claims) || !step.claims.length)
      fail('唯一交集步骤缺少完整结论');

    if (!exactFields(trace, TRACE_FIELDS) || trace.scope !== 'root' ||
        trace.version !== 2 || trace.status !== 'proved' ||
        !same(trace.finish, { type: 'goal' }) ||
        !same(trace.target, candidate.target))
      fail('公共重放不是闭合的根级目标证明');
    if (!Array.isArray(trace.imports) || trace.imports.length ||
        !Array.isArray(trace.assumptions) || trace.assumptions.length)
      fail('公共重放不得含导入或假设');
    if (!Array.isArray(trace.steps) || trace.steps.length !== 1)
      fail('公共重放必须恰好包含根步骤一次');
    const traceBefore = validState(trace.before, n, '完整 trace 重放前状态');
    const traceAssumed = validState(trace.assumed, n, '完整 trace 假设后状态');
    const traceAfter = validState(trace.after, n, '完整 trace 重放后状态');
    if (!same(traceBefore, initial) || !same(traceAssumed, initial))
      fail('完整 trace 的起始或假设状态与盘面不符');

    if (typeof Certificate.directGoalSteps !== 'function')
      fail('公共 Certificate.directGoalSteps 不可用');
    const goalSteps = Certificate.directGoalSteps(trace, candidate.target);
    if (!Array.isArray(goalSteps) || goalSteps.length !== 1 ||
        goalSteps[0]?.index !== 0)
      fail('完整 trace 含有不进入目标依赖链的额外步骤');

    const entry = trace.steps[0];
    if (!exactFields(entry, ENTRY_FIELDS) || entry.index !== 0 ||
        entry.scope !== 'root' || entry.version !== 2 ||
        entry.provider !== 'composition' || entry.variant !== OP ||
        entry.trust !== 'atomic' || !Array.isArray(entry.children) ||
        entry.children.length || !same(entry.step, step))
      fail('第 1 步的完整重放记录格式、角色或步骤不符');
    const entryBefore = validState(entry.before, n, '第 1 步前状态');
    if (!same(entryBefore, initial))
      fail('第 1 步前状态与完整 trace 起始状态不符');
    if (!same(entry.refs, step.premises))
      fail('步骤 refs 与根前提引用不符');

    const eightAdj = Core.buildAdj(N);
    const allCells = Array.from({ length: n }, (_, cell) => cell);
    const seenRefs = new Set(), referencedClues = new Set();
    let totalUsed = 0;
    const metas = step.premises.map((ref, index) => {
      if (!plain(ref)) fail(`第 ${index + 1} 个前提不是普通引用`);
      if (exactFields(ref, ['kind']) && ref.kind === 'total') {
        const key = 'total';
        if (seenRefs.has(key)) fail('唯一交集不得重复引用同一前提');
        seenRefs.add(key);
        totalUsed++;
        if (!Number.isInteger(candidate.total))
          fail('总雷数前提缺少有效的总雷数证据');
        const cells = allCells.filter(cell => initial[cell] === UNK);
        const flags = allCells.filter(cell => initial[cell] === MINE).length;
        const value = candidate.total - flags;
        if (!cells.length || value < 0 || value > cells.length)
          fail('总雷数前提不能形成当前未定格的合法计数');
        return {
          ref, kind: 'total', clueCell: null, support: allCells,
          fact: { cells: cells.slice(), side: 'exact', value },
        };
      }
      if (exactFields(ref, ['kind', 'cell']) && ref.kind === 'clue') {
        if (!validCell(ref.cell, n)) fail('线索前提格越界');
        const key = 'clue:' + ref.cell;
        if (seenRefs.has(key)) fail('唯一交集不得重复引用同一前提');
        seenRefs.add(key);
        const clue = candidate.clues.find(item => item.cell === ref.cell);
        if (!clue) fail('唯一交集引用了未授权的数字线索');
        referencedClues.add(ref.cell);
        const support = eightAdj[ref.cell];
        const cells = support.filter(cell => initial[cell] === UNK).sort((a, b) => a - b);
        const flags = support.filter(cell => initial[cell] === MINE).length;
        const value = clue.value - flags;
        if (!cells.length || value < 0 || value > cells.length)
          fail('数字线索前提不能形成当前未定格的合法计数');
        return {
          ref, kind: 'clue', clueCell: ref.cell, support: support.slice(),
          fact: { cells, side: 'exact', value },
        };
      }
      fail('单算子范围只接受直接 total 或授权 clue 前提');
    });
    if (totalUsed > 1 || totalUsed !== (candidate.total === null ? 0 : 1))
      fail('总雷数证据必须与 proof.total 一一对应');
    if (referencedClues.size !== candidate.clues.length ||
        candidate.clues.some(clue => !referencedClues.has(clue.cell)))
      fail('proof.clues 含未被本步骤使用的额外线索');

    const facts = metas.map(meta => meta.fact);
    const derived = Composition.uniqueIntersection(facts, step.args.val);
    if (!derived || !Array.isArray(derived.common) || !derived.common.length ||
        !Array.isArray(derived.items) || !derived.items.length)
      fail('独立重算的唯一交集为空或不成立');
    for (let removed = 1; removed < facts.length; removed++) {
      const remaining = facts
        .filter((_, index) => index !== removed)
        .map(fact => ({
          cells: fact.cells.slice(), side: fact.side, value: fact.value,
        }));
      const without = Composition.uniqueIntersection(remaining, step.args.val);
      if (without && same(without.common, derived.common) &&
          same(without.items, derived.items))
        fail(`第 ${removed + 1} 个局部前提没有贡献：删去后交集与结论都不变`);
    }

    const claims = step.claims.map((claim, index) => {
      validateClaimShape(claim, index, n);
      return { id: claim.id, cell: claim.prop.body.cell, val: claim.prop.body.val };
    });
    if (claims.length !== derived.items.length ||
        claims.some((item, index) =>
          item.cell !== derived.items[index].cell ||
          item.val !== derived.items[index].val))
      fail('全部根 claims 必须与独立推导逐格、逐值、按序恰好一致');

    const targetClaim = claims.find(item => item.cell === candidate.target.cell);
    if (!targetClaim || targetClaim.val !== candidate.target.value)
      fail('全部根 claims 没有推出证明目标的指定结果');

    const expectedFacts = step.claims.map(claim => ({
      kind: 'prop', id: claim.id, scope: 'root', content: claim.prop,
    }));
    if (!same(entry.facts, expectedFacts))
      fail('步骤发表的 facts 与根 claims 不完整或不一致');

    const expectedPremises = step.premises.map((ref, index) => ({
      ref, prop: null, fact: facts[index],
    }));
    if (!same(entry.premises, expectedPremises))
      fail('完整 trace 前提引用或独立重算的计数事实不符');

    const readSet = new Set(), expectedReads = [];
    for (const meta of metas)
      for (const cell of meta.support)
        if (initial[cell] !== UNK && !readSet.has(cell)) {
          readSet.add(cell);
          expectedReads.push({ cell, val: initial[cell] });
        }
    if (!same(entry.reads, expectedReads))
      fail('完整 trace 的盘面读取记录与当前前提不符');

    const expectedAfter = initial.slice();
    for (const item of claims) {
      if (initial[item.cell] !== UNK)
        fail('唯一交集结论不得改写已经确定的盘面格');
      expectedAfter[item.cell] = item.val;
    }
    const entryAfter = validState(entry.after, n, '第 1 步后状态');
    if (!same(entryAfter, expectedAfter) || !same(traceAfter, expectedAfter))
      fail('完整 trace 的最终盘面必须只写入全部声明结论');

    return {
      proof: candidate, trace, initial, entry, step, val: step.args.val,
      facts, metas, whole: facts[0], parts: facts.slice(1),
      common: derived.common.slice(), conclusions: derived.items.map(item => ({ ...item })),
      target: { ...candidate.target }, expectedAfter,
      clueValues: new Map(candidate.clues.map(clue => [clue.cell, clue.value])),
      total: candidate.total,
    };
  }

  function readReplay(proof, suppliedTrace, options = {}) {
    if (!Certificate || typeof Certificate.verifyProof !== 'function' ||
        typeof Certificate.directGoalSteps !== 'function')
      fail('公共 Certificate 重放接口不可用');
    if (!Composition || typeof Composition.uniqueIntersection !== 'function')
      fail('公共 uniqueIntersection 重算接口不可用');
    if (!View || typeof View.createProofWriter !== 'function')
      fail('公共 ProofWriter 接口不可用');
    if (!canonicalData(proof))
      fail('原 proof 的类型、原型、数组空洞或属性描述符不符合完整证书');
    let candidate;
    try {
      candidate = structuredClone(proof);
    } catch (_) {
      fail('证明无法结构化复制');
    }
    if (!looksLikeProof(candidate)) return null;

    let checked;
    try {
      checked = Certificate.verifyProof(structuredClone(candidate));
    } catch (error) {
      fail('Certificate.verifyProof 异常：' + (error?.message || String(error)));
    }
    if (!checked?.ok || !checked.trace)
      fail('Certificate.verifyProof 失败：' +
        ((checked?.errors || ['未返回完整 trace']).join('；')));
    const trace = checked.trace;
    if (!canonicalData(trace))
      fail('公共重放 trace 不符合规范数据结构');
    if (!canonicalData(suppliedTrace))
      fail('传入 trace 的类型、原型、数组空洞或属性描述符不符合完整重放记录');
    if (!same(suppliedTrace, trace))
      fail('传入 trace 与公共重放的完整 trace 不一致');
    const model = validateReplay(candidate, trace);
    const hasInput = !!options && owns(options, 'input') &&
      options.input !== undefined;
    if (hasInput) validateInputBinding(candidate, options.input);
    model.inputBound = hasInput;
    return model;
  }

  function validateCountFact(fact, n, label) {
    if (!plain(fact) || !Array.isArray(fact.cells) || !fact.cells.length ||
        fact.cells.some((cell, index) =>
          !validCell(cell, n) || (index > 0 && fact.cells[index - 1] >= cell)) ||
        !['min', 'max', 'exact'].includes(fact.side) ||
        !Number.isInteger(fact.value) || fact.value < 0 ||
        fact.value > fact.cells.length)
      fail(label + '不是有效计数事实');
  }

  function validateUniqueStepClaims(step, entry, candidate, n) {
    if (!exactFields(step, STEP_FIELDS) || step.kind !== 'operator' || step.op !== OP)
      fail('唯一交集步骤格式或算子不符');
    if (!exactFields(step.args, ['val']) ||
        (step.args.val !== SAFE && step.args.val !== MINE))
      fail('唯一交集参数 val 必须是 0 或 1');
    if (!Array.isArray(step.children) || step.children.length)
      fail('唯一交集步骤不得含子证明');
    if (!Array.isArray(step.premises) || step.premises.length < 2)
      fail('唯一交集至少需要整体事实和一个局部事实');
    if (!Array.isArray(step.claims) || !step.claims.length)
      fail('唯一交集步骤缺少完整结论');
    if (!exactFields(entry, ENTRY_FIELDS) || !Array.isArray(entry.premises) ||
        entry.premises.length !== step.premises.length ||
        !same(entry.refs, step.premises))
      fail('唯一交集步骤的完整重放引用不符');
    const before = validState(entry.before, n, '唯一交集步骤前状态');
    const facts = entry.premises.map((premise, index) => {
      if (!plain(premise) || !plain(premise.ref) || !same(premise.ref, step.premises[index]) ||
          !premise.fact)
        fail('唯一交集步骤的前提引用不符');
      validateCountFact(premise.fact, n, '唯一交集步骤的前提');
      const knownMines = premise.fact.cells.filter(cell => before[cell] === MINE).length;
      const cells = premise.fact.cells.filter(cell => before[cell] === UNK);
      return { cells, side: premise.fact.side, value: premise.fact.value - knownMines };
    });
    const derived = Composition.uniqueIntersection(facts, step.args.val);
    if (!derived || !Array.isArray(derived.common) || !derived.common.length ||
        !Array.isArray(derived.items) || !derived.items.length)
      fail('独立重算的唯一交集为空或不成立');
    if (step.claims.length !== derived.items.length)
      fail('全部根 claims 必须与独立推导逐格、逐值、按序恰好一致');
    const seenIds = new Set();
    step.claims.forEach((claim, index) => {
      if (!exactFields(claim, CLAIM_FIELDS) || !Number.isSafeInteger(claim.id) ||
          claim.id < 1 || seenIds.has(claim.id) ||
          !exactFields(claim.prop, PROP_FIELDS) || claim.prop.theory !== 'bool' ||
          !exactFields(claim.prop.body, BODY_FIELDS) ||
          !validCell(claim.prop.body.cell, n) ||
          (claim.prop.body.val !== SAFE && claim.prop.body.val !== MINE))
        fail('唯一交集步骤 claims 的编号、命题或格值不符合完整原子结论');
      seenIds.add(claim.id);
      const item = derived.items[index];
      if (claim.prop.body.cell !== item.cell || claim.prop.body.val !== item.val)
        fail('全部根 claims 必须与独立推导逐格、逐值、按序恰好一致');
    });
    const expectedFacts = step.claims.map(claim => ({
      kind: 'prop', id: claim.id, scope: 'root', content: claim.prop,
    }));
    if (!same(entry.facts, expectedFacts))
      fail('步骤发表的 facts 与根 claims 不完整或不一致');
    return step.claims.map(claim => ({
      id: claim.id, cell: claim.prop.body.cell, val: claim.prop.body.val,
    }));
  }

  function validateCrossSourceStep(entry, candidate, n) {
    const step = entry.step;
    if (!exactFields(step, STEP_FIELDS) || step.kind !== 'operator' ||
        step.op !== 'x.count-source' ||
        !exactFields(step.args, ['clue']) ||
        !exactFields(step.args.clue, ['cell', 'value']) ||
        !Array.isArray(step.premises) || step.premises.length !== 0 ||
        !Array.isArray(step.children) || step.children.length !== 0 ||
        !Array.isArray(step.claims) || step.claims.length !== 1 ||
        !same(entry.refs, []) || !Array.isArray(entry.premises) ||
        entry.premises.length !== 0)
      fail('X 来源步骤格式不符');
    const clue = step.args.clue;
    if (!validCell(clue.cell, n) || !Number.isInteger(clue.value) || clue.value < 0)
      fail('X 来源步骤的线索无效');
    const auth = candidate.clues.find(item => item.cell === clue.cell &&
      item.value === clue.value && item.cross === true && item.reach === 2);
    if (!auth) fail('X 来源步骤引用了未授权线索');
    const before = validState(entry.before, n, 'X 来源步骤前状态');
    const after = validState(entry.after, n, 'X 来源步骤后状态');
    if (!same(before, after)) fail('X 来源步骤不得改变盘面');
    const ctx = {
      ...candidate, N: candidate.N, n, rows: candidate.rows.slice(),
      facts: before.slice(), clues: candidate.clues.map(item => ({ ...item })),
      cross: true, reach: 2, version: 2,
      multi: false, liar: false, wall: false, cancellation: false,
    };
    const analysis = CrossCountSource.analyze(ctx,
      { st: before.slice(), version: 2 }, { cell: clue.cell, value: clue.value });
    if (!analysis || analysis.reach !== 2)
      fail('X 来源步骤未通过十字线独立重算');
    const claim = step.claims[0], prop = claim?.prop, body = prop?.body;
    if (!exactFields(claim, CLAIM_FIELDS) || !Number.isSafeInteger(claim.id) ||
        claim.id < 1 || !exactFields(prop, PROP_FIELDS) || prop.theory !== 'count' ||
        !exactFields(body, FACT_FIELDS) || body.side !== 'exact' ||
        !same(body.cells, analysis.cells) || body.value !== analysis.need)
      fail('X 来源步骤的十字线格组或余量不符');
    const expectedFact = {
      kind: 'prop', id: claim.id, scope: 'root', content: claim.prop,
    };
    if (!same(entry.facts, [expectedFact]))
      fail('X 来源步骤的发表事实不符');
    if (!same(entry.reads, analysis.reads))
      fail('X 来源步骤的盘面读取记录不符');
    const flags = analysis.flags.slice().sort((a, b) => a - b);
    if (analysis.known !== flags.length || analysis.need !== clue.value - flags.length)
      fail('X 来源步骤的已知旗余量不符');
    const knownSafe = analysis.all.filter(cell => cell !== analysis.clue.cell &&
      before[cell] === SAFE).sort((a, b) => a - b);
    return {
      entry, step, claim, analysis, clue,
      cells: analysis.cells.slice().sort((a, b) => a - b),
      flags, knownSafe, need: analysis.need,
      reads: analysis.reads.map(read => ({ ...read })),
    };
  }

  function validateCrossBoundStep(entry, candidate, sourceById, n) {
    const step = entry.step;
    if (!exactFields(step, ['kind', 'id', 'bound', 'rule', 'conclusions']) ||
        step.kind !== 'bound' || !Number.isSafeInteger(step.id) || step.id < 1 ||
        !exactFields(step.bound, FACT_FIELDS) ||
        !exactFields(step.rule, ['type', 'from']) ||
        step.rule.type !== 'remainder' ||
        !Array.isArray(step.rule.from) || step.rule.from.length !== 2 ||
        !Array.isArray(step.conclusions) || !step.conclusions.length)
      fail('X 余量步骤格式不符');
    const refs = step.rule.from;
    for (const ref of refs)
      if (!exactFields(ref, ['kind', 'scope', 'id']) || ref.kind !== 'prop' ||
          ref.scope !== 'root' || !Number.isSafeInteger(ref.id))
        fail('X 余量步骤前提引用不符');
    if (refs[0].id === refs[1].id)
      fail('X 余量步骤必须消费两条不同来源计数');
    const second = sourceById.get(refs[0].id), first = sourceById.get(refs[1].id);
    if (!first || !second)
      fail('X 余量步骤必须直接消费两条 X 来源计数');
    if (first.need !== 1 || second.need <= 1)
      fail('X 余量步骤需要第一组恰有 1 颗雷且第二组更多');
    const firstCells = sorted(first.cells), secondCells = sorted(second.cells);
    const shared = sorted(secondCells.filter(cell => firstCells.includes(cell)));
    const exclusive = sorted(secondCells.filter(cell => !firstCells.includes(cell)));
    const expectedMin = second.need - first.need;
    if (!shared.length || !exclusive.length || expectedMin <= 0 ||
        exclusive.length !== expectedMin)
      fail('X 余量步骤的独有格数不足以承接余量下界');
    if (!same(step.bound.cells, exclusive) || step.bound.side !== 'min' ||
        step.bound.value !== expectedMin)
      fail('X 余量步骤的下界与来源余量不符');
    if (step.conclusions.length !== exclusive.length ||
        step.conclusions.some((item, index) =>
          !exactFields(item, ['cell', 'val']) ||
          item.cell !== exclusive[index] || item.val !== MINE))
      fail('X 余量步骤必须逐格宣布全部独有格为雷');
    if (!same(entry.refs, refs) || !Array.isArray(entry.premises) ||
        entry.premises.length !== 2)
      fail('X 余量步骤重放引用不符');
    const expectedFacts = [second.claim.prop.body, first.claim.prop.body];
    if (!entry.premises.every((premise, index) =>
        exactFields(premise, ['ref', 'fact']) &&
        same(premise.ref, refs[index]) &&
        same(premise.fact, expectedFacts[index])))
      fail('X 余量步骤前提事实与来源不符');
    const expectedFact = {
      kind: 'bound', id: step.id, scope: 'root', content: step.bound,
    };
    if (!same(entry.facts, [expectedFact]))
      fail('X 余量步骤的发表事实不符');
    const before = validState(entry.before, n, 'X 余量步骤前状态');
    const after = validState(entry.after, n, 'X 余量步骤后状态');
    const support = sorted([...new Set([...firstCells, ...secondCells])]);
    const expectedReads = support.map(cell => ({ cell, val: before[cell] }));
    if (!same(entry.reads, expectedReads))
      fail('X 余量步骤的盘面读取记录不符');
    const expectedAfter = before.slice();
    for (const cell of exclusive) {
      if (expectedAfter[cell] !== UNK)
        fail('X 余量步骤不得改写已经确定的格');
      expectedAfter[cell] = MINE;
    }
    if (!same(after, expectedAfter))
      fail('X 余量步骤只应把独有格写为雷');
    return {
      entry, step, refs, first, second, shared, exclusive,
      firstCells, secondCells, expectedMin,
    };
  }

  function validateCrossChain(candidate, trace, n) {
    if (trace.steps.length !== 4 ||
        trace.steps[0].step?.kind !== 'operator' ||
        trace.steps[0].step?.op !== 'x.count-source' ||
        trace.steps[1].step?.kind !== 'operator' ||
        trace.steps[1].step?.op !== 'x.count-source' ||
        trace.steps[2].step?.kind !== 'bound' ||
        trace.steps[2].step?.rule?.type !== 'remainder' ||
        trace.steps[3].step?.kind !== 'operator' ||
        trace.steps[3].step?.op !== OP)
      fail('X 唯一交集链必须恰为两条 X 来源、一个余量和一个唯一交集步骤');
    const sources = trace.steps.slice(0, 2)
      .map(entry => validateCrossSourceStep(entry, candidate, n));
    if (sources[0].claim.id === sources[1].claim.id)
      fail('X 来源步骤的结论编号重复');
    const sourceById = new Map(sources.map(info => [info.claim.id, info]));
    const bound = validateCrossBoundStep(trace.steps[2], candidate, sourceById, n);
    const uniqueEntry = trace.steps[3], step = uniqueEntry.step;
    if (!exactFields(step, STEP_FIELDS) || step.kind !== 'operator' ||
        step.op !== OP || !exactFields(step.args, ['val']) ||
        step.args.val !== 1 || !Array.isArray(step.premises) ||
        step.premises.length !== 2 || !Array.isArray(step.children) ||
        step.children.length !== 0 || !Array.isArray(step.claims) ||
        !step.claims.length)
      fail('X 唯一交集步骤格式不符');
    const expectedRefs = [
      { kind: 'prop', scope: 'root', id: bound.first.claim.id },
      { kind: 'prop', scope: 'root', id: bound.second.claim.id },
    ];
    if (!same(step.premises, expectedRefs))
      fail('X 唯一交集步骤必须引用第一组与第二组的来源计数');
    if (!same(uniqueEntry.refs, expectedRefs) ||
        !Array.isArray(uniqueEntry.premises) ||
        uniqueEntry.premises.length !== 2)
      fail('X 唯一交集步骤的重放前提引用不符');
    const expectedProps = [bound.first.claim.prop, bound.second.claim.prop];
    const expectedPremiseFacts = [
      bound.first.claim.prop.body, bound.second.claim.prop.body,
    ];
    if (!uniqueEntry.premises.every((premise, index) =>
        exactFields(premise, ['ref', 'prop', 'fact']) &&
        same(premise.ref, expectedRefs[index]) &&
        same(premise.prop, expectedProps[index]) &&
        same(premise.fact, expectedPremiseFacts[index])))
      fail('X 唯一交集步骤前提命题或事实与来源不符');
    const before = validState(uniqueEntry.before, n, 'X 唯一交集步骤前状态');
    if (!bound.exclusive.every(cell => before[cell] === MINE))
      fail('X 余量步骤推出的雷没有进入唯一交集步骤的已知雷状态');
    const expectedReads = [], readSet = new Set();
    for (const premise of uniqueEntry.premises) {
      for (const cell of premise.fact.cells) {
        if (before[cell] !== UNK && !readSet.has(cell)) {
          readSet.add(cell);
          expectedReads.push({ cell, val: before[cell] });
        }
      }
    }
    expectedReads.sort((a, b) => a.cell - b.cell);
    if (!same(uniqueEntry.reads, expectedReads))
      fail('X 唯一交集步骤的已知格读取记录不符');
    if (!bound.exclusive.every(cell =>
        uniqueEntry.reads.some(read => read.cell === cell && read.val === MINE)))
      fail('X 唯一交集步骤没有读取余量步骤推出的已知雷');
    const rawFacts = uniqueEntry.premises.map(premise => ({
      cells: premise.fact.cells.slice(),
      side: premise.fact.side,
      value: premise.fact.value,
    }));
    const reducedFacts = rawFacts.map(fact => {
      const knownMines = fact.cells.filter(cell => before[cell] === MINE).length;
      const cells = fact.cells.filter(cell => before[cell] === UNK);
      return { cells, side: fact.side, value: fact.value - knownMines };
    });
    const derived = Composition.uniqueIntersection(reducedFacts, step.args.val);
    const rawDerived = Composition.uniqueIntersection(rawFacts, step.args.val);
    const firstExclusive = sorted(bound.firstCells
      .filter(cell => !bound.secondCells.includes(cell)));
    if (!derived || !Array.isArray(derived.items) ||
        derived.items.some(item => item.val !== SAFE) ||
        !same(sorted(derived.items.map(item => item.cell)), firstExclusive) ||
        (rawDerived && same(rawDerived.common, derived.common) &&
          same(rawDerived.items, derived.items)))
      fail('X 余量步骤的已知雷没有实际参与唯一交集推导');
    if (!derived.items.some(item => item.cell === candidate.target.cell &&
        item.val === candidate.target.value))
      fail('X 唯一交集步骤没有推出目标格');
    if (step.claims.some(claim =>
        claim.prop.body.val !== SAFE ||
        !bound.firstCells.includes(claim.prop.body.cell)))
      fail('X 唯一交集结论必须只落在第一组独有格且全为空');
  }

  function validateMultiStepReplay(candidate, trace) {
    if (!candidate || candidate.version !== 2 || candidate.mode !== 'direct')
      fail('只接受 v2 direct 多步唯一交集直接证明');
    if (!fields(candidate, [...PROOF_FIELDS]) ||
        Reflect.ownKeys(candidate).some(key => typeof key !== 'string' ||
          !PROOF_FIELDS.has(key)))
      fail('proof 含有未支持的顶层字段');
    if (!Number.isInteger(candidate.N) || candidate.N < 1 ||
        !Core.validRows(candidate.N, candidate.rows, false))
      fail('盘面尺寸或行编码无效');
    const N = candidate.N, n = N * N;
    for (const name of RULE_FLAGS)
      if (owns(candidate, name) && typeof candidate[name] !== 'boolean')
        fail('规则标记元数据无效：' + name);
    if (owns(candidate, 'coloring') && candidate.coloring !== 'checker')
      fail('完整证明不得改变数字读法');
    if (owns(candidate, 'reach') && candidate.reach !== 2)
      fail('完整证明不得使用扩展线索范围');
    if (owns(candidate, 'verified') && candidate.verified !== true)
      fail('proof 自报的 verified 元数据无效');
    if (owns(candidate, 'verifyErrors') &&
        (!Array.isArray(candidate.verifyErrors) || candidate.verifyErrors.length))
      fail('proof 自报的 verifyErrors 元数据无效');
    if (owns(candidate, 'stats') && !plain(candidate.stats))
      fail('proof.stats 元数据不是普通对象');
    if (owns(candidate, 'selection') && !plain(candidate.selection))
      fail('proof.selection 元数据不是普通对象');
    const initial = Array.from(Core.parseRows(N, candidate.rows, false));
    if (!Array.isArray(candidate.facts) || !same(candidate.facts, initial))
      fail('proof.facts 与盘面已知事实不符');
    if (!exactFields(candidate.target, ['cell', 'value']) ||
        !Core.validTarget(candidate.target, n) ||
        initial[candidate.target.cell] !== UNK)
      fail('证明目标不是盘面中的未定格');
    if (!owns(candidate, 'total') ||
        candidate.total !== null &&
          (!Number.isInteger(candidate.total) || candidate.total < 0 || candidate.total > n))
      fail('证明总雷数元数据无效');
    if (!Array.isArray(candidate.clues))
      fail('证明缺少授权数字线索列表');
    const crossProof = candidate.cross === true;
    if (crossProof) {
      if (candidate.reach !== 2)
        fail('完整证明不得使用扩展线索范围');
      for (const name of RULE_FLAGS)
        if (name !== 'cross' && candidate[name] === true)
          fail('完整证明不得混入其他规则：' + name);
      if (owns(candidate, 'coloring') && candidate.coloring !== 'checker')
        fail('完整证明不得改变数字读法');
    }
    const seenClues = new Set();
    for (const clue of candidate.clues) {
      if (crossProof) {
        if (!exactFields(clue, ['cell', 'value', 'cross', 'reach']) ||
            !validCell(clue.cell, n) || !Number.isInteger(clue.value) ||
            clue.value < 0 || clue.cross !== true || clue.reach !== 2 ||
            seenClues.has(clue.cell))
          fail('授权数字线索格式无效或重复');
      } else if (!exactFields(clue, ['cell', 'value']) || !validCell(clue.cell, n) ||
          seenClues.has(clue.cell)) {
        fail('授权数字线索格式无效或重复');
      }
      seenClues.add(clue.cell);
    }
    if (crossProof) {
      const ctx = {
        ...candidate, N, n, rows: candidate.rows.slice(), facts: initial.slice(),
        clues: candidate.clues.map(item => ({ ...item })),
        cross: true, reach: 2, version: 2,
        multi: false, liar: false, wall: false, cancellation: false,
      };
      for (const clue of candidate.clues) {
        const info = CrossCountSource.analyze(ctx,
          { st: initial.slice(), version: 2 },
          { cell: clue.cell, value: clue.value });
        if (!info || info.reach !== 2)
          fail('授权数字线索与盘面读数不符');
      }
    } else if (Core.clueEvidenceError(N, candidate.rows, initial, candidate.clues,
      false, false, false, false, false)) {
      fail('授权数字线索与盘面读数不符');
    }

    const root = candidate.root;
    if (!exactFields(root, ROOT_FIELDS) || root.scope !== 'root' ||
        root.direct !== true || !same(root.finish, { type: 'goal' }))
      fail('根节点必须是 root 作用域的闭合直接目标');
    if (!Array.isArray(root.imports) || root.imports.length ||
        !Array.isArray(root.assumptions) || root.assumptions.length)
      fail('根节点不得含导入或假设');
    if (!Array.isArray(root.steps) || root.steps.length < 2)
      fail('多步唯一交集链至少需要两个根步骤');

    if (!exactFields(trace, TRACE_FIELDS) || trace.scope !== 'root' ||
        trace.version !== 2 || trace.status !== 'proved' ||
        !same(trace.finish, { type: 'goal' }) ||
        !same(trace.target, candidate.target))
      fail('公共重放不是闭合的根级目标证明');
    if (!Array.isArray(trace.imports) || trace.imports.length ||
        !Array.isArray(trace.assumptions) || trace.assumptions.length)
      fail('公共重放不得含导入或假设');
    if (!Array.isArray(trace.steps) || trace.steps.length !== root.steps.length)
      fail('完整 trace 的步骤数或链型不符');
    const traceBefore = validState(trace.before, n, '完整 trace 重放前状态');
    const traceAssumed = validState(trace.assumed, n, '完整 trace 假设后状态');
    const traceAfter = validState(trace.after, n, '完整 trace 重放后状态');
    if (!same(traceBefore, initial) || !same(traceAssumed, initial))
      fail('完整 trace 的起始或假设状态与盘面不符');

    let previous = initial.slice();
    for (let index = 0; index < trace.steps.length; index++) {
      const entry = trace.steps[index];
      if (!exactFields(entry, ENTRY_FIELDS) || entry.index !== index ||
          entry.scope !== 'root' || entry.version !== 2 ||
          !Array.isArray(entry.children) || entry.children.length ||
          !same(entry.step, root.steps[index]))
        fail(`第 ${index + 1} 步的完整重放记录格式或步骤不符`);
      const entryBefore = validState(entry.before, n, `第 ${index + 1} 步前状态`);
      const entryAfter = validState(entry.after, n, `第 ${index + 1} 步后状态`);
      if (!same(entryBefore, previous))
        fail(`第 ${index + 1} 步前状态与完整 trace 不符`);
      if (entry.step?.kind === 'bound' && owns(entry.step, 'claims'))
        fail(`第 ${index + 1} 步计数步骤不得夹带额外 claims`);
      if (entry.step?.kind === 'operator' && entry.step.op === OP)
        validateUniqueStepClaims(entry.step, entry, candidate, n);
      previous = entryAfter;
    }
    if (!same(previous, traceAfter))
      fail('最后一步之后的状态与完整 trace 最终盘面不符');
    if (crossProof) validateCrossChain(candidate, trace, n);

    if (typeof Certificate.directGoalSteps !== 'function')
      fail('公共 Certificate.directGoalSteps 不可用');
    const goalSteps = Certificate.directGoalSteps(trace, candidate.target);
    if (crossProof) {
      const indices = Array.isArray(goalSteps) ? goalSteps.map(entry => entry?.index) : [];
      const required = [0, 1, trace.steps.length - 1];
      if (!Array.isArray(goalSteps) ||
          required.some(index => !indices.includes(index)) ||
          indices.some(index => !Number.isInteger(index) || index < 0 ||
            index >= trace.steps.length) ||
          indices.length !== new Set(indices).size)
        fail('完整 trace 含有不进入目标依赖链的额外步骤');
    } else if (!Array.isArray(goalSteps) || goalSteps.length !== trace.steps.length ||
        goalSteps.some((entry, index) => entry.index !== index)) {
      fail('完整 trace 含有不进入目标依赖链的额外步骤');
    }
    return { proof: candidate, trace, initial, entries: trace.steps };
  }

  function walkUniqueEntries(trace, candidate, n) {
    if (!trace || typeof trace !== 'object') return;
    for (const entry of trace.steps || []) {
      if (entry?.step?.kind === 'operator' && entry.step.op === OP)
        validateUniqueStepClaims(entry.step, entry, candidate, n);
      for (const child of entry?.children || [])
        walkUniqueEntries(child?.trace, candidate, n);
    }
    for (const child of trace.children || [])
      walkUniqueEntries(child?.trace, candidate, n);
  }

  // Raw canonical structure is checked before any traversal, so accessors,
  // exotic prototypes, holes or non-data descriptors are never read.
  function validateProofData(proof) {
    if (!proof || typeof proof !== 'object' || Array.isArray(proof))
      fail('原 proof 的类型、原型、数组空洞或属性描述符不符合完整证书');
    if (!canonicalData(proof))
      fail('原 proof 的类型、原型、数组空洞或属性描述符不符合完整证书');
  }

  // Full proof trees (refutation/cases/subproofs) legally publish claims on
  // operator steps inside nested nodes. Collect only those actual step
  // objects, so claims in metadata/rule/ref/deep or nested inside a claim
  // remain unauthorized in every mode.
  function treeStepSet(proof) {
    const allowed = new Set();
    const visitNode = node => {
      if (!plain(node)) return;
      if (Array.isArray(node.steps)) for (const step of node.steps) visitStep(step);
      if (node.finish?.type === 'cases-refuted' && Array.isArray(node.finish.cases))
        for (const item of node.finish.cases)
          if (plain(item)) visitNode(item.node);
    };
    const visitStep = step => {
      if (!plain(step)) return;
      if (step.kind === 'operator') {
        allowed.add(step);
        if (Array.isArray(step.children)) {
          if (step.op === 'sequence') {
            for (const child of step.children) visitStep(child);
          } else {
            for (const node of step.children) visitNode(node);
          }
        }
        return;
      }
      if (step.kind === 'lemma') {
        visitNode(step.proof);
        return;
      }
      if (step.kind === 'bound' && step.rule?.type === 'count-refutation') {
        visitNode(step.rule?.proof);
        return;
      }
      if (step.kind === 'derive' && step.rule?.type === 'cases' &&
          Array.isArray(step.rule.cases)) {
        for (const item of step.rule.cases)
          if (plain(item)) visitNode(item.node);
      }
    };
    visitNode(proof.root);
    return allowed;
  }

  // Direct chains accept claims only at the top-level operator steps. Other
  // proof modes use the full tree render/check path and allow claims only on
  // the actual operator steps of that tree.
  function validateClaimsContainers(proof, options = {}) {
    validateProofData(proof);
    const directChain = options?.directChain !== false;
    const treeSteps = directChain ? null : treeStepSet(proof);
    const walk = (value, path) => {
      if (value === null || typeof value !== 'object') return;
      if (Array.isArray(value)) {
        for (let index = 0; index < value.length; index++) {
          const descriptor = Object.getOwnPropertyDescriptor(value, String(index));
          walk(descriptor.value, path.concat(String(index)));
        }
        return;
      }
      for (const key of Object.keys(value)) {
        const descriptor = Object.getOwnPropertyDescriptor(value, key);
        const next = path.concat(key);
        if (key === 'claims') {
          if (directChain) {
            const allowed = next.length === 4 && next[0] === 'root' &&
              next[1] === 'steps' && next[3] === 'claims' &&
              /^(0|[1-9]\d*)$/.test(next[2]);
            if (!allowed)
              fail('证明含未授权 claims 容器：' + next.join('.'));
            const steps = proof.root?.steps;
            const index = Number(next[2]);
            const step = Array.isArray(steps) ? steps[index] : null;
            if (!plain(step) || step.kind !== 'operator')
              fail('claims 只允许出现在实际 operator 步骤顶层：' + next.join('.'));
          } else if (!treeSteps.has(value)) {
            fail('证明含未授权 claims 容器：' + next.join('.'));
          }
          if (!Array.isArray(descriptor.value))
            fail('operator 步骤顶层 claims 必须是数组：' + next.join('.'));
        }
        walk(descriptor.value, next);
      }
    };
    walk(proof, []);
  }

  // Strict validator for a multi-step chain containing unique-intersection.
  // Raw proof/trace are checked before cloning; the complete trace must be
  // closed, every step must belong to the target dependency chain, every
  // unique step must publish exactly its independently recomputed claims, and
  // the frozen input/evidence/rule binding must match the proof.
  function validateChain(proof, suppliedTrace, options = {}) {
    if (!Certificate || typeof Certificate.verifyProof !== 'function' ||
        typeof Certificate.directGoalSteps !== 'function')
      fail('公共 Certificate 重放接口不可用');
    if (!Composition || typeof Composition.uniqueIntersection !== 'function')
      fail('公共 uniqueIntersection 重算接口不可用');
    validateClaimsContainers(proof, { directChain: true });
    if (!canonicalData(suppliedTrace))
      fail('传入 trace 的类型、原型、数组空洞或属性描述符不符合完整重放记录');
    let candidate;
    try {
      candidate = structuredClone(proof);
    } catch (_) {
      fail('证明无法结构化复制');
    }
    let checked;
    try {
      checked = Certificate.verifyProof(structuredClone(candidate));
    } catch (error) {
      fail('Certificate.verifyProof 异常：' + (error?.message || String(error)));
    }
    if (!checked?.ok || !checked.trace)
      fail('Certificate.verifyProof 失败：' +
        ((checked?.errors || ['未返回完整 trace']).join('；')));
    const trace = checked.trace;
    if (!canonicalData(trace))
      fail('公共重放 trace 不符合规范数据结构');
    if (!same(suppliedTrace, trace))
      fail('传入 trace 与公共重放的完整 trace 不一致');
    if (!options || !owns(options, 'input') || options.input === undefined)
      fail('需要该轮原始提示 input，以核对最小证据');
    const flat = candidate.mode === 'direct' && candidate.root?.direct === true &&
      Array.isArray(candidate.root?.steps) &&
      candidate.root.steps.length === trace.steps.length &&
      trace.steps.every(entry => !entry.children?.length);
    if (flat && candidate.root.steps.length === 1) {
      validateReplay(candidate, trace);
    } else if (flat) {
      validateMultiStepReplay(candidate, trace);
    } else {
      fail('只接受闭合、根级、无假设、无子分支的 direct 含唯一交集链');
    }
    validateInputBinding(candidate, options.input);
    return { proof: candidate, trace, inputBound: true };
  }

  function inspect(proof, suppliedTrace, options = {}) {
    return readReplay(proof, suppliedTrace, options);
  }

  function cardContent(api, model) {
    const conclusionRefs = new Map();
    const regionRefs = new Map();
    const cellRef = cell => {
      if (!conclusionRefs.has(cell)) conclusionRefs.set(cell, api.letter(cell));
      return conclusionRefs.get(cell);
    };
    const regionRef = cells => {
      if (cells.length === 1) return cellRef(cells[0]);
      const key = cells.join(',');
      if (!regionRefs.has(key)) regionRefs.set(key, api.group(cells.slice()));
      return regionRefs.get(key);
    };
    const clueRefs = new Map();
    const clueRef = cell => {
      if (!clueRefs.has(cell)) clueRefs.set(cell, api.clue(cell));
      return clueRefs.get(cell);
    };
    const sourceRef = meta => meta.kind === 'total'
      ? '总雷数' : clueRef(meta.clueCell);
    const title = model.conclusions.map(item =>
      item.val === MINE
        ? `${cellRef(item.cell)}是雷`
        : `${cellRef(item.cell)}为空`).join('，');
    const unit = model.val === MINE ? '雷' : '空格';
    const one = model.val === MINE ? '一颗雷' : '一个空格';
    const atLeast = model.val === MINE ? '至少有一颗雷' : '至少有一个空格';
    const wholeRef = regionRef(model.whole.cells);
    const whole = model.metas[0];
    const partRefs = model.parts.map(part => regionRef(part.cells));
    const partClause = partRefs.length === 1
      ? `${partRefs[0]}里${atLeast}`
      : `${partRefs.map(ref => `“${ref}”`).join('、')}里都${atLeast}`;
    const commonRef = regionRef(model.common);
    const outside = model.whole.cells.filter(cell => !model.common.includes(cell));
    const outsideRefs = outside.map(cellRef).join('、');
    const knownMines = model.initial.filter(value => value === MINE).length;
    const wholeStatement = whole.kind === 'total'
      ? `总雷数是 ${model.total}` +
        (knownMines ? `，盘面已标出 ${knownMines} 颗雷；` : '；') +
        `${wholeRef}里正好只剩${one}。`
      : `由${sourceRef(whole)}，${wholeRef}里正好只剩${one}。`;
    const lines = [
      wholeStatement,
      ...model.metas.slice(1).map((part, index) =>
        `由${sourceRef(part)}，${partRefs[index]}里${atLeast}。`),
      `${wholeRef}里只有${one}，而${partClause}；` +
        `所以这个唯一的${unit}必须在${commonRef}中。`,
    ];
    if (model.common.length === 1) {
      lines.push(outside.length
        ? `${commonRef}就是唯一的${unit}，${outsideRefs}都不能是${unit}。`
        : `${commonRef}就是唯一的${unit}。`);
    } else {
      lines.push(outside.length
        ? `还不能确定${commonRef}中哪一格是${unit}，但${outsideRefs}不能再是${unit}。`
        : '具体是哪一格还不能定。');
    }
    lines.push(`因此${model.conclusions.map(item =>
      item.val === MINE
        ? `${cellRef(item.cell)}是雷`
        : `${cellRef(item.cell)}为空`).join('、')}。`);
    lines.push(`通用规律见${api.wiki('unique-intersection', '唯一空格或唯一雷必在共同格')}。`);
    return { title, text: lines };
  }

  function plainText(value) {
    return String(value)
      .replace(/<br\s*\/?>/gi, ' ')
      .replace(/<[^>]*>/g, '')
      .replace(/&lt;/g, '<').replace(/&gt;/g, '>').replace(/&amp;/g, '&')
      .replace(/\s+/g, ' ')
      .trim();
  }

  function expectedGroupSequence(model) {
    const input = [model.whole, ...model.parts, { cells: model.common }]
      .map(item => item.cells);
    const seen = new Set(), out = [];
    for (const cells of input) {
      if (cells.length <= 1) continue;
      const key = cells.join(',');
      if (seen.has(key)) continue;
      seen.add(key);
      out.push(cells.slice());
    }
    return out;
  }

  function expectedColoring(groups) {
    const sets = groups.map(cells => new Set(cells));
    const members = new Map();
    for (const cell of new Set(groups.flatMap(cells => cells))) {
      const key = sets.map(set => set.has(cell) ? '1' : '0').join('');
      if (!members.has(key)) members.set(key, []);
      members.get(key).push(cell);
    }
    const atoms = [...members.values()].filter(cells => cells.length > 1);
    const cells = new Set(atoms.flat());
    return { atoms, cells };
  }

  function assertCard(card, model) {
    if (!card || card.scope !== 'root' || card.role !== 'derive' ||
        !same(card.recordIndices, [0]) ||
        !same(card.before, model.initial) ||
        !same(card.after, model.expectedAfter) ||
        card.opts.targetCell !== model.target.cell)
      fail('唯一交集卡片的作用域、前后状态或目标格不符');
    const expectedNew = sorted(model.conclusions.map(item => item.cell));
    const actualNew = sorted(card.opts.newCells || []);
    if (!sameCells(expectedNew, actualNew))
      fail('唯一交集卡片没有写定全部根 claims');
    const title = plainText(card.title), body = plainText(card.text);
    const allText = `${title} ${body}`;
    if (BANNED.test(allText) || ARITHMETIC.test(allText))
      fail('卡片含有手法名、抽象术语、算式、坐标或占位符');
    const outside = model.whole.cells.filter(cell => !model.common.includes(cell));
    if (!outside.length && /都不能是/.test(body))
      fail('共同格以外没有其他格时不得出现悬空的反值结论');
    const expected = expectedTitle(model.conclusions, card.opts.letters);
    if (title !== expected)
      fail('卡片标题必须逐一直接写出全部雷空结论');
    const ordered = model.conclusions.map(item => {
      const label = card.opts.letters.get(item.cell);
      if (!label) fail('卡片结论缺少字面字母');
      return item.val === MINE ? `${label}是雷` : `${label}为空`;
    });
    const wantedBody = ordered.join('、');
    const at = body.indexOf(wantedBody);
    if (at < 0 || body.indexOf(wantedBody, at + wantedBody.length) >= 0)
      fail('卡片正文必须按根 claims 顺序完整且恰好公布一次结论');
    if (!String(card.text).includes('proof-wiki.html#unique-intersection'))
      fail('卡片必须链接唯一交集的通用 Wiki 说明');
    for (const item of model.conclusions) {
      if (!card.opts.letters.has(item.cell) || card.before[item.cell] !== UNK)
        fail('每条根 claim 必须作为当前未知格的明确字母结论出现');
    }
    const labels = [...card.opts.letters.values()];
    if (new Set(labels).size !== labels.length)
      fail('同一张唯一交集卡片出现了重复字母');

    const expectedGroups = expectedGroupSequence(model);
    const actualGroups = (card.references.groups || []).map(sorted);
    if (actualGroups.length !== expectedGroups.length ||
        actualGroups.some((cells, index) => !sameCells(cells, expectedGroups[index])))
      fail('多格整体、局部区域或共同格必须逐一用 api.group 引用');

    const expectedColors = expectedColoring(expectedGroups);
    const actualColored = new Set(card.opts.regionColors.keys());
    if (actualColored.size !== expectedColors.cells.size ||
        [...expectedColors.cells].some(cell => !actualColored.has(cell)))
      fail('多格区域的非重叠染色范围与前提区域不符');
    const colorByAtom = [];
    for (const atom of expectedColors.atoms) {
      const color = card.opts.regionColors.get(atom[0]);
      if (!color || atom.some(cell => card.opts.regionColors.get(cell) !== color))
        fail('同一块非重叠区域没有统一染色');
      colorByAtom.push(color);
    }
    if (new Set(colorByAtom).size !== colorByAtom.length)
      fail('不同非重叠区域复用了同一颜色');
    for (const cell of actualColored)
      if (card.before[cell] !== UNK)
        fail('已经确定的盘面格不得进入唯一交集区域染色');

    const expectedClues = model.metas
      .filter(meta => meta.kind === 'clue')
      .map(meta => meta.clueCell);
    const actualClues = card.references.clues || [];
    if (!sameCells(actualClues.slice().sort((a, b) => a - b),
        uniqueSorted(expectedClues)) ||
        expectedClues.some(cell => card.opts.clueBadges.get(cell) === undefined))
      fail('授权数字线索必须逐一用公共线索徽标引用');
  }

  function renderChain(proof, suppliedTrace, options = {}) {
    const model = readReplay(proof, suppliedTrace, options);
    if (!model) return null;
    const writer = options.writer || View.createProofWriter(model.proof);
    const number = Number.isInteger(options.number) && options.number >= 1
      ? options.number : 1;
    const card = writer.card({
      number,
      before: model.initial.slice(),
      conclusions: model.conclusions.map(item => ({ ...item })),
      css: 'punified-card px-unique-intersection',
      describe: api => cardContent(api, model),
    });
    card.title = String(card.title).replace(/绿框\s*/g, '');
    card.text = String(card.text).replace(/绿框\s*/g, '');
    card.before = model.initial.slice();
    card.scope = 'root';
    card.role = 'derive';
    card.recordIndices = [0];
    assertCard(card, model);

    const html = writer.html(model.proof, [card], options.assumedCells || []);
    for (const color of new Set(card.opts.regionColors.values()))
      if (!html.includes('wr-' + color))
        fail(`HTML 棋盘缺少 ${color} 区域染色`);
    if (!html || !html.includes('proof-wiki.html#unique-intersection'))
      fail('HTML 输出不完整');
    const text = writer.text([card]);
    if (!text || /undefined|NaN/.test(text))
      fail('文本输出不完整');
    const colors = new Map(card.opts.regionColors);
    model.cardCount = 1;
    return {
      writer, cards: [card], analysis: model,
      items: [{
        entry: model.entry, entries: [model.entry],
        analysis: model, card, writer,
      }],
      recordIndices: [0], html, text, colors,
    };
  }

  function render(proof, suppliedTrace, options = {}) {
    return renderChain(proof, suppliedTrace, options);
  }

  function html(proof, suppliedTrace, options = {}) {
    return renderChain(proof, suppliedTrace, options)?.html || '';
  }

  function text(proof, suppliedTrace, options = {}) {
    return renderChain(proof, suppliedTrace, options)?.text || '';
  }

  function handles(opOrStep) {
    if (typeof opOrStep === 'string') return opOrStep === OP;
    return !!opOrStep && typeof opOrStep === 'object' && opOrStep.op === OP;
  }

  return Object.freeze({
    OP, handles, inspect, analyze: inspect, inspectTrace: inspect,
    renderChain, render, html, text, validateChain, validateProofData, validateClaimsContainers,
  });
});
