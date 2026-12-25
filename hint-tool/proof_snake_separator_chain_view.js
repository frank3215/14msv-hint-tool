/* Complete reader for checked [S] four-neighbor separator chains:
 *   source... -> count.conn-separator -> count-fill
 *   source... -> count.conn-separator -> bool.unique-intersection
 *   source(total) -> (reduce-known* -> count.conn-separator -> count-fill)*
 *                 -> reduce-known* -> bool.domino-partner-cover-safe
 *
 * The adapter owns no search or mathematics. Every entry independently replays
 * the complete certificate, compares the supplied trace field for field, and
 * maps every replayed step exactly once to one final conclusion card.
 */
(function (root, factory) {
  if (typeof module === 'object' && module.exports)
    module.exports = factory(require('./proof_core.js'), require('./proof_view.js'),
      require('./proof_certificate.js'));
  else root.HintProofSnakeSeparatorChainView = factory(root.HintProofCore,
    root.HintProofView, null,
    () => root.HintProofCertificate);
})(typeof self !== 'undefined' ? self : this, function (Core, View, Certificate, getCertificate) {
  'use strict';

  const { UNK, SAFE, MINE } = Core;
  const OP = 'count.conn-separator';
  const SOURCE = 'source';
  const FILL = 'count-fill';
  const UNIQUE = 'bool.unique-intersection';
  const REDUCE = 'reduce-known';
  const COVER = 'bool.domino-partner-cover-safe';
  const COLORS = ['blue', 'orange', 'violet'];
  const BANNED = /名额|容量|扣除|扣去|扣减|份雷|联名|枚举|反证|分类|假设|undefined|NaN|\u0001|\u0002/;
  const ARITHMETIC = /\d\s*[+\-−=]\s*\d/;
  const fail = message => { throw new Error('S 四邻分隔链图卡：' + message); };
  const owns = (value, key) => Object.prototype.hasOwnProperty.call(value, key);
  const plain = value => value !== null && typeof value === 'object' &&
    !Array.isArray(value) && Object.getPrototypeOf(value) === Object.prototype;
  const fields = (value, keys) => plain(value) &&
    Reflect.ownKeys(value).every(key => typeof key === 'string' && keys.includes(key));
  const sorted = cells => Array.from(cells).sort((a, b) => a - b);
  const unique = values => [...new Set(values)];
  const sameCells = (a, b) => Array.isArray(a) && Array.isArray(b) &&
    a.length === b.length && a.every((cell, index) => cell === b[index]);
  const validCell = (cell, n) => Number.isInteger(cell) && cell >= 0 && cell < n;
  const strictCells = (cells, n) => Array.isArray(cells) && cells.length > 0 &&
    cells.every((cell, index) =>
      validCell(cell, n) && (index === 0 || cells[index - 1] < cell));

  function canonicalData(value, active = new WeakSet()) {
    if (value === null || typeof value !== 'object')
      return typeof value !== 'function' && typeof value !== 'symbol' &&
        !(typeof value === 'number' && Object.is(value, -0));
    const array = Array.isArray(value), keys = Reflect.ownKeys(value);
    if (array ? Object.getPrototypeOf(value) !== Array.prototype : !plain(value))
      return false;
    if (active.has(value)) return false;
    if (array && (keys.length !== value.length + 1 ||
        !keys.every(key => key === 'length' || typeof key === 'string' &&
          String(Number(key)) === key && Number(key) >= 0 &&
          Number(key) < value.length))) return false;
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
    if (!plain(a) || !plain(b) ||
        Object.getPrototypeOf(a) !== Object.getPrototypeOf(b)) return false;
    return sameOwnFields(a, b, active);
  }

  function same(a, b) {
    return sameValue(a, b, new WeakMap());
  }

  function certificateAPI() {
    return Certificate ||
      (typeof getCertificate === 'function' ? getCertificate() : null);
  }

  function validState(value, n, label) {
    if (!Array.isArray(value) && !ArrayBuffer.isView(value)) fail(label + '缺失');
    const state = Array.from(value);
    if (state.length !== n ||
        state.some(item => item !== UNK && item !== SAFE && item !== MINE))
      fail(label + '不是有效的盘面状态');
    return state;
  }

  function orthAdjacency(N) {
    const n = N * N;
    return Array.from({ length: n }, (_, cell) => {
      const row = Math.floor(cell / N), col = cell % N, out = [];
      if (row > 0) out.push(cell - N);
      if (col > 0) out.push(cell - 1);
      if (col + 1 < N) out.push(cell + 1);
      if (row + 1 < N) out.push(cell + N);
      return out;
    });
  }

  function isSourceStep(step) {
    return step?.kind === 'bound' && step?.rule?.type === SOURCE;
  }

  function isReduceStep(step) {
    return step?.kind === 'bound' && step?.rule?.type === REDUCE;
  }

  function isSeparatorStep(step) {
    return step?.kind === 'operator' && step?.op === OP;
  }

  function isFillStep(step) {
    return step?.kind === 'derive' && step?.rule?.type === FILL;
  }

  function isCoverStep(step) {
    return step?.kind === 'operator' && step?.op === COVER;
  }

  function legacyChainShape(proof) {
    const steps = proof?.root?.steps;
    if (!Array.isArray(steps) || steps.length < 3) return null;
    for (let index = 1; index + 1 < steps.length; index++) {
      if (!isSeparatorStep(steps[index]) ||
          !steps.slice(0, index).every(isSourceStep))
        continue;
      const tail = steps[index + 1];
      if (isFillStep(tail))
        return { separatorIndex: index, kind: 'fill' };
      if (tail?.kind === 'operator' && tail?.op === UNIQUE)
        return { separatorIndex: index, kind: 'unique' };
    }
    return null;
  }

  function requiredPathShape(proof) {
    const steps = proof?.root?.steps;
    if (!Array.isArray(steps) || steps.length < 4 ||
        !isSourceStep(steps[0]) || !isCoverStep(steps.at(-1)))
      return null;
    const units = [];
    let cursor = 1;
    while (cursor < steps.length - 1) {
      const start = cursor, reductions = [];
      while (cursor < steps.length - 1 && isReduceStep(steps[cursor])) {
        reductions.push(cursor);
        cursor++;
        if (reductions.length > 2) return null;
      }
      if (cursor + 1 < steps.length &&
          isSeparatorStep(steps[cursor]) && isFillStep(steps[cursor + 1])) {
        const indices = [...reductions, cursor, cursor + 1];
        if (!units.length) indices.unshift(0);
        if (indices.length < 2 || indices.length > 4) return null;
        units.push({
          indices,
          reductions,
          separatorIndex: cursor,
          fillIndex: cursor + 1,
          first: !units.length,
        });
        cursor += 2;
        continue;
      }
      cursor = start;
      break;
    }
    if (!units.length) return null;
    const trailing = [];
    while (cursor < steps.length - 1 && isReduceStep(steps[cursor])) {
      trailing.push(cursor);
      cursor++;
      if (trailing.length > 2) return null;
    }
    if (cursor !== steps.length - 1 || !isCoverStep(steps[cursor]))
      return null;
    return {
      kind: 'required-path',
      sourceIndex: 0,
      units,
      trailing,
      coverIndex: cursor,
    };
  }

  function chainShape(proof) {
    return requiredPathShape(proof) || legacyChainShape(proof);
  }

  function looksLikeChain(proof) {
    return chainShape(proof) !== null;
  }

  function verifyCompleteProof(proof, suppliedTrace) {
    const Cert = certificateAPI();
    if (!Cert || typeof Cert.verifyProof !== 'function')
      fail('公共 Certificate.verifyProof 不可用');
    if (!canonicalData(proof))
      fail('原 proof 的类型、原型、数组字段或属性描述符不符合完整证书');
    let candidate;
    try {
      candidate = structuredClone(proof);
    } catch (_) {
      fail('证明无法结构化复制');
    }
    let checked;
    try {
      checked = Cert.verifyProof(structuredClone(candidate));
    } catch (error) {
      fail('Certificate.verifyProof 异常：' + (error?.message || String(error)));
    }
    if (!checked?.ok || !checked.trace)
      fail('Certificate.verifyProof 失败：' +
        ((checked?.errors || ['未返回完整 trace']).join('；')));
    const trace = checked.trace;
    if (!suppliedTrace || Array.isArray(suppliedTrace) ||
        !same(suppliedTrace, trace))
      fail('传入的 trace 与公共重放的完整 trace 不一致');

    if (!candidate || candidate.version !== 2 || candidate.mode !== 'direct' ||
        candidate.snake !== true)
      fail('只接受 v2 [S] 直接证明');
    if (!fields(candidate, ['version', 'N', 'rows', 'facts', 'clues',
      'conn', 'outside', 'quad', 'triple', 'multi', 'liar', 'wall', 'total',
      'domino', 'snake', 'target', 'root', 'mode', 'stats', 'verified',
      'verifyErrors', 'cancellation', 'cross', 'p', 'e', 'balance']))
      fail('完整 proof 含有未支持的字段');
    for (const name of ['conn', 'multi', 'liar', 'wall', 'cancellation', 'cross',
      'domino', 'outside', 'quad', 'triple', 'p', 'e', 'balance'])
      if (candidate[name] !== undefined && candidate[name] !== false)
        fail('完整链不得混入其他规则：' + name);
    const root = candidate.root;
    if (plain(root) && owns(root, 'children'))
      fail('根证明必须没有子节点');
    if (!plain(root) ||
        !fields(root, ['scope', 'imports', 'assumptions', 'steps',
          'finish', 'direct']) ||
        Reflect.ownKeys(root).length !== 6 ||
        root.scope !== 'root' || root.direct !== true ||
        !same(root.finish, { type: 'goal' }))
      fail('根证明必须是 root 作用域、直接完成目标的闭合完整链');
    if (!Array.isArray(root.imports) || root.imports.length ||
        !Array.isArray(root.assumptions) || root.assumptions.length)
      fail('根证明必须没有导入或假设');
    const shape = chainShape(candidate);
    if (!shape)
      fail('根证明不是受支持的 [S] 四邻分隔链');
    const requiredPath = shape.kind === 'required-path';
    if (requiredPath) {
      if (!Number.isInteger(candidate.total) ||
          !Array.isArray(candidate.clues) || candidate.clues.length)
        fail('必经链只接受总雷数与 [S]，不得夹带数字线索');
    } else {
      if (candidate.total != null)
        fail('只接受不读取总雷数的 v2 [S] 直接证明');
      if (root.steps.length !== shape.separatorIndex + 2)
        fail('完整链步骤数或链型不符：分隔步骤及其原子收尾之后不得追加额外步骤');
    }

    const N = candidate.N, n = N * N;
    const wantedTarget = requiredPath ? SAFE : MINE;
    if (!Number.isInteger(N) || N < 1 || !Core.validRows(N, candidate.rows, false) ||
        !plain(candidate.target) || !fields(candidate.target, ['cell', 'value']) ||
        !Core.validTarget(candidate.target, n) || candidate.target.value !== wantedTarget)
      fail('盘面或雷目标无效');
    const initial = Array.from(Core.parseRows(N, candidate.rows, false));
    if (candidate.facts !== undefined) {
      let declared;
      try { declared = Array.from(candidate.facts); }
      catch (_) { fail('证书记载的盘面事实无效'); }
      if (!same(declared, initial))
        fail('证书记载的盘面事实与 rows 不符');
    }
    if (!requiredPath) {
      if (!Array.isArray(candidate.clues) || !candidate.clues.length)
        fail('至少需要一条授权数字线索');
      const clueCells = new Set();
      for (const clue of candidate.clues) {
        if (!fields(clue, ['cell', 'value']) || !validCell(clue.cell, n) ||
            !Number.isInteger(clue.value) || clueCells.has(clue.cell))
          fail('授权数字线索无效或重复');
        clueCells.add(clue.cell);
      }
      if (Core.clueEvidenceError(N, candidate.rows, initial, candidate.clues,
        false, false, false, false, false))
        fail('授权数字线索与盘面读数不符');
    }

    if (trace.version !== 2 || trace.status !== 'proved' ||
        trace.scope !== 'root' || !same(trace.finish, { type: 'goal' }) ||
        !same(trace.target, candidate.target))
      fail('公共重放不是闭合的根级目标证明');
    if (!Array.isArray(trace.imports) || trace.imports.length ||
        !Array.isArray(trace.assumptions) || trace.assumptions.length ||
        trace.children !== undefined &&
          (!Array.isArray(trace.children) || trace.children.length))
      fail('公共重放不得含导入、假设或子节点');
    if (!Array.isArray(trace.steps) || trace.steps.length !== root.steps.length ||
        trace.steps.length < (requiredPath ? 4 : 3))
      fail('完整 trace 的步骤数或链型不符');
    const traceBefore = validState(trace.before, n, '完整 trace 重放前状态');
    if (!same(traceBefore, initial))
      fail('完整 trace 重放前状态与盘面不符');
    if (owns(trace, 'assumed') && trace.assumed !== undefined) {
      const assumed = validState(trace.assumed, n, '完整 trace 假设后状态');
      if (!same(assumed, initial))
        fail('完整 trace 不得引入假设状态');
    }
    const traceAfter = validState(trace.after, n, '完整 trace 重放后状态');

    let previous = initial;
    for (let index = 0; index < trace.steps.length; index++) {
      const entry = trace.steps[index];
      if (!plain(entry) || entry.index !== index || entry.scope !== 'root' ||
          entry.version !== 2 ||
          entry.children !== undefined &&
            (!Array.isArray(entry.children) || entry.children.length) ||
          !same(entry.step, root.steps[index]))
        fail(`第 ${index + 1} 步与根步骤或完整重放不符`);
      const before = validState(entry.before, n, `第 ${index + 1} 步前状态`);
      const after = validState(entry.after, n, `第 ${index + 1} 步后状态`);
      if (!same(before, previous))
        fail(`第 ${index + 1} 步与上一步的盘面不连续`);
      previous = after;
    }
    if (!same(previous, traceAfter))
      fail('最后一步之后的状态与完整 trace 最终盘面不符');
    if (typeof Cert.directGoalSteps !== 'function')
      fail('公共 Certificate.directGoalSteps 不可用');
    const goalSteps = Cert.directGoalSteps(trace, candidate.target);
    if (!Array.isArray(goalSteps) || goalSteps.length !== trace.steps.length ||
        goalSteps.some((entry, index) => entry?.index !== index))
      fail('完整 trace 含有不进入目标依赖链的额外步骤');
    return { proof: candidate, trace, entries: trace.steps, initial, checked, shape };
  }

  function inspectSource(entry, index, replay, eightAdj) {
    const { proof, initial } = replay;
    const n = proof.N * proof.N;
    const step = entry.step;
    if (!fields(step, ['kind', 'id', 'bound', 'rule']) ||
        step.kind !== 'bound' || !Number.isSafeInteger(step.id) || step.id < 1)
      fail(`第 ${index + 1} 步不是规范的 source 计数准备`);
    const bound = step.bound;
    if (!fields(bound, ['cells', 'side', 'value']) ||
        bound.side !== 'exact' || !strictCells(bound.cells, n) ||
        !Number.isInteger(bound.value) || bound.value < 1 ||
        bound.value > bound.cells.length)
      fail(`第 ${index + 1} 步的 source 计数格组无效`);
    if (!fields(step.rule, ['type', 'from']) || step.rule.type !== SOURCE ||
        !Array.isArray(step.rule.from) || step.rule.from.length !== 1)
      fail(`第 ${index + 1} 步不是单线索 source`);
    const ref = step.rule.from[0];
    if (!(fields(ref, ['kind', 'cell']) ||
          fields(ref, ['kind', 'cell', 'value'])) ||
        ref.kind !== 'clue' || !validCell(ref.cell, n))
      fail(`第 ${index + 1} 步的 source 来源不是授权数字线索`);
    const matches = proof.clues.filter(clue =>
      clue.cell === ref.cell && (ref.value === undefined || clue.value === ref.value));
    if (matches.length !== 1)
      fail(`第 ${index + 1} 步的线索引用不唯一或越权`);
    const clue = matches[0];
    if (initial[clue.cell] !== SAFE)
      fail(`第 ${index + 1} 步的线索格不是已知安全格`);
    const neighbors = Array.from(eightAdj[clue.cell] || []);
    const expectedCells = neighbors.filter(cell => initial[cell] === UNK).sort((a, b) => a - b);
    const knownFlags = neighbors.filter(cell => initial[cell] === MINE);
    const expectedValue = clue.value - knownFlags.length;
    if (expectedValue < 1 || expectedValue > expectedCells.length ||
        !sameCells(bound.cells, expectedCells) || bound.value !== expectedValue)
      fail(`第 ${index + 1} 步的 source 格组无法从盘面和授权线索独立重算`);
    if (!Array.isArray(entry.reads) || entry.reads.length !== neighbors.length)
      fail(`第 ${index + 1} 步没有完整读取线索八邻`);
    const readCells = new Set();
    for (const read of entry.reads) {
      if (!fields(read, ['cell', 'val']) || !neighbors.includes(read.cell) ||
          readCells.has(read.cell) || read.val !== initial[read.cell])
        fail(`第 ${index + 1} 步的线索八邻读取与原始盘面不符`);
      readCells.add(read.cell);
    }
    if (neighbors.some(cell => !readCells.has(cell)))
      fail(`第 ${index + 1} 步遗漏了线索八邻`);

    if (!Array.isArray(entry.refs) || entry.refs.length !== 1 ||
        !same(entry.refs[0], ref))
      fail(`第 ${index + 1} 步的 refs 与 source 来源不符`);
    if (!Array.isArray(entry.facts) || entry.facts.length !== 1)
      fail(`第 ${index + 1} 步必须只发表一条 source 计数`);
    const fact = entry.facts[0];
    if (!fields(fact, ['kind', 'id', 'scope', 'content']) ||
        fact.kind !== 'bound' || fact.id !== step.id || fact.scope !== 'root' ||
        !same(fact.content, bound))
      fail(`第 ${index + 1} 步发表的 source 计数与步骤声明不符`);
    if (!Array.isArray(entry.premises) || entry.premises.length !== 1 ||
        !fields(entry.premises[0], ['ref', 'fact', 'source']) ||
        !same(entry.premises[0].ref, ref) ||
        !same(entry.premises[0].fact, bound) ||
        !same(entry.premises[0].source, {
          cells: expectedCells.slice(),
          side: 'exact',
          value: expectedValue,
          known: knownFlags.length,
          clue: { cell: clue.cell, value: clue.value },
          all: neighbors.slice(),
        }))
      fail(`第 ${index + 1} 步记录的线索前提与重放不符`);
    if (!same(entry.before, entry.after))
      fail(`第 ${index + 1} 步的 source 不得改变盘面`);
    return {
      index, id: step.id, clue: { ...clue }, ref, knownFlags: knownFlags.length,
      bound: { cells: bound.cells.slice(), side: bound.side, value: bound.value },
      cells: bound.cells.slice(), entry,
    };
  }

  function inspectSeparator(entry, index, replay, sourcesById, orth, chainKind) {
    const { proof } = replay;
    const n = proof.N * proof.N;
    const step = entry.step;
    if (!fields(step, ['kind', 'op', 'premises', 'args', 'claims', 'children']) ||
        step.kind !== 'operator' || step.op !== OP ||
        !plain(step.args) || Reflect.ownKeys(step.args).length ||
        !Array.isArray(step.children) || step.children.length ||
        !Array.isArray(step.premises) || step.premises.length !== 2 ||
        !Array.isArray(step.claims) || step.claims.length !== 1)
      fail('分隔步骤必须是平直、无参数、恰含两侧前提与一个 cut 结论的 [S] 分隔');
    if (!Array.isArray(entry.refs) || !same(entry.refs, step.premises) ||
        !Array.isArray(entry.premises) || entry.premises.length !== 2)
      fail('分隔步骤的 refs 或 premises 与声明不符');

    const claim = step.claims[0];
    if (!fields(claim, ['id', 'prop']) ||
        !Number.isSafeInteger(claim.id) || claim.id < 1 ||
        !fields(claim.prop, ['theory', 'body']) || claim.prop.theory !== 'count' ||
        !fields(claim.prop.body, ['cells', 'side', 'value']))
      fail('分隔步骤的结论不是计数事实');
    const cutBody = claim.prop.body;
    if (cutBody.side !== 'min' || cutBody.value !== 1 ||
        !strictCells(cutBody.cells, n) || cutBody.cells.length !== 1)
      fail('cut 必须是至少一雷的单格 min 结论，才能由 count-fill 直接写定');
    const cutCell = cutBody.cells[0];
    if (cutCell !== proof.target.cell || proof.target.value !== MINE ||
        entry.before[cutCell] !== UNK)
      fail('单格 cut 必须就是尚未确定的目标格，且目标为雷');
    if (!Array.isArray(entry.facts) || entry.facts.length !== 1)
      fail('分隔步骤必须只发表一条 cut 事实');
    const fact = entry.facts[0];
    if (!fields(fact, ['kind', 'id', 'scope', 'content']) ||
        fact.kind !== 'prop' || fact.id !== claim.id || fact.scope !== 'root' ||
        !same(fact.content, claim.prop))
      fail('分隔步骤发表的 cut 事实与结论不符');

    const usedSources = new Set();
    const sides = [];
    for (let sideIndex = 0; sideIndex < 2; sideIndex++) {
      const ref = step.premises[sideIndex];
      const tracePremise = entry.premises[sideIndex];
      if (!fields(tracePremise, ['ref', 'prop', 'fact']) ||
          !same(tracePremise.ref, ref))
        fail(`分隔步骤第 ${sideIndex + 1} 个前提的引用与声明不符`);
      if (fields(ref, ['kind', 'cell']) && ref.kind === 'flag') {
        if (!validCell(ref.cell, n) || entry.before[ref.cell] !== MINE)
          fail('已知旗前提不是当前盘面的旗');
        const expected = { cells: [ref.cell], side: 'min', value: 1 };
        if (tracePremise.prop !== null || !same(tracePremise.fact, expected))
          fail('已知旗前提的事实与盘面不符');
        sides.push({ kind: 'flag', cells: [ref.cell], fact: expected, ref });
        continue;
      }
      if (!fields(ref, ['kind', 'scope', 'id']) || ref.kind !== 'bound' ||
          ref.scope !== 'root' || !Number.isSafeInteger(ref.id))
        fail('分隔步骤只接受 source 计数或已知旗作为两侧前提');
      const source = sourcesById.get(ref.id);
      if (!source || usedSources.has(ref.id))
        fail('分隔步骤的前提必须是尚未重复使用的前置 source');
      usedSources.add(ref.id);
      if (!source.cells.every(cell => entry.before[cell] === UNK) ||
          !fields(tracePremise.prop, ['theory', 'body']) ||
          tracePremise.prop.theory !== 'count' ||
          !same(tracePremise.prop.body, source.bound) ||
          !same(tracePremise.fact, source.bound) ||
          source.bound.value < 1)
        fail('source 前提在当前盘面不能保证该侧有雷');
      sides.push({
        kind: 'source', cells: source.cells.slice(),
        fact: { ...source.bound, cells: source.bound.cells.slice() },
        ref, source,
      });
    }
    if ([...sourcesById.keys()].some(id => !usedSources.has(id)))
      fail('存在未进入分隔结论的 source 额外步骤');
    const targetSides = sides
      .map((side, sideIndex) => side.cells.includes(proof.target.cell) ? sideIndex : -1)
      .filter(sideIndex => sideIndex >= 0);
    if (chainKind === 'fill') {
      if (targetSides.length)
        fail('目标格不能同时属于两侧前提，否则“两边已有雷”不再是独立的盘面事实');
    } else {
      if (targetSides.length !== 1)
        fail('唯一交集收尾要求目标格恰属于一侧 source 前提');
      const targetSide = sides[targetSides[0]];
      if (targetSide.kind !== 'source' || targetSide.source.bound.value !== 1 ||
          targetSide.cells.length < 2)
        fail('唯一交集收尾的目标 source 必须恰有 1 颗雷并留有剩余未知格');
    }

    const expectedReads = [];
    for (let cell = 0; cell < n; cell++)
      if (entry.before[cell] !== UNK)
        expectedReads.push({ cell, val: entry.before[cell] });
    if (!Array.isArray(entry.reads) || !same(entry.reads, expectedReads))
      fail('分隔步骤读取的已知格与当前盘面不符');

    const blocked = new Set(cutBody.cells);
    const frontier = sides[0].cells.filter(cell => !blocked.has(cell));
    const goals = new Set(sides[1].cells.filter(cell => !blocked.has(cell)));
    if (!frontier.length || !goals.size)
      fail('去掉 cut 后两侧都必须仍有可放雷的格');
    const seen = new Set(frontier), queue = frontier.slice();
    for (let at = 0; at < queue.length; at++) {
      const cell = queue[at];
      if (goals.has(cell))
        fail('不经过 cut 时两侧仍能四邻相通');
      for (const neighbor of orth[cell]) {
        if (blocked.has(neighbor) || entry.before[neighbor] === SAFE ||
            seen.has(neighbor))
          continue;
        seen.add(neighbor);
        queue.push(neighbor);
      }
    }

    return {
      index, entry, claimId: claim.id, cut: cutBody.cells.slice(),
      cutBody: { ...cutBody, cells: cutBody.cells.slice() },
      sides, usedSources,
    };
  }

  function inspectFill(entry, index, separator, replay) {
    const { proof } = replay;
    const n = proof.N * proof.N;
    const step = entry.step;
    if (!fields(step, ['kind', 'rule', 'conclusions']) ||
        step.kind !== 'derive' || !fields(step.rule, ['type', 'from']) ||
        step.rule.type !== FILL)
      fail('最后一步必须是 count-fill');
    const ref = { kind: 'prop', scope: 'root', id: separator.claimId };
    if (!same(step.rule.from, ref) ||
        !Array.isArray(entry.refs) || entry.refs.length !== 1 ||
        !same(entry.refs[0], ref) ||
        !Array.isArray(entry.premises) || entry.premises.length !== 1 ||
        !fields(entry.premises[0], ['ref', 'fact']) ||
        !same(entry.premises[0].ref, ref) ||
        !same(entry.premises[0].fact, separator.cutBody) ||
        !Array.isArray(entry.facts) || entry.facts.length)
      fail('count-fill 必须只消费分隔步骤刚发表的单格 cut');
    const conclusions = [{ cell: separator.cut[0], val: MINE }];
    if (!Array.isArray(step.conclusions) || !same(step.conclusions, conclusions) ||
        !Array.isArray(entry.reads) ||
        !same(entry.reads, [{ cell: separator.cut[0], val: UNK }]))
      fail('count-fill 必须把唯一未定 cut 推成雷');
    const expectedAfter = Array.from(entry.before);
    expectedAfter[separator.cut[0]] = MINE;
    if (!same(entry.before, separator.entry.after) ||
        !same(entry.after, expectedAfter))
      fail('count-fill 前后状态或唯一写定格不符');
    return { kind: 'fill', index, entry, ref, conclusions, target: separator.cut[0] };
  }

  function inspectUnique(entry, index, separator, replay, eightAdj) {
    const { proof } = replay;
    const n = proof.N * proof.N;
    const step = entry.step;
    if (!fields(step, ['kind', 'op', 'premises', 'args', 'claims', 'children']) ||
        step.kind !== 'operator' || step.op !== UNIQUE ||
        !fields(step.args, ['val']) || step.args.val !== 1 ||
        !Array.isArray(step.children) || step.children.length ||
        !Array.isArray(step.premises) || step.premises.length !== 2 ||
        !Array.isArray(step.claims) || step.claims.length < 2)
      fail('唯一交集收尾必须是 val=1、无分支、只接授权线索与刚得分隔结果的平直算子');
    if (!Array.isArray(entry.refs) || !same(entry.refs, step.premises) ||
        !Array.isArray(entry.premises) || entry.premises.length !== 2)
      fail('唯一交集收尾的 refs 或 premises 与声明不符');

    const targetSourceSides = separator.sides.filter(side =>
      side.kind === 'source' && side.cells.includes(proof.target.cell));
    if (targetSourceSides.length !== 1)
      fail('唯一交集收尾必须只补完分隔步骤中含目标的那一条 source');
    const targetSide = targetSourceSides[0];
    const source = targetSide.source;
    if (!source || source.bound.side !== 'exact' || source.bound.value !== 1 ||
        source.bound.cells.length < 2)
      fail('唯一交集只接受恰有 1 颗雷且还有剩余未知格的 source');

    const clueRef = step.premises[0];
    if (!(fields(clueRef, ['kind', 'cell']) ||
          fields(clueRef, ['kind', 'cell', 'value'])) ||
        clueRef.kind !== 'clue' || !validCell(clueRef.cell, n) ||
        clueRef.cell !== source.clue.cell ||
        (clueRef.value !== undefined && clueRef.value !== source.clue.value))
      fail('唯一交集收尾必须引用产生目标侧 source 的原授权线索');
    const authorized = proof.clues.filter(clue => clue.cell === clueRef.cell &&
      (clueRef.value === undefined || clue.value === clueRef.value));
    if (authorized.length !== 1)
      fail('唯一交集收尾的线索引用不唯一或越权');
    const clue = authorized[0];
    const neighbors = Array.from(eightAdj[clue.cell] || []);
    const knownFlags = neighbors.filter(cell => entry.before[cell] === MINE);
    const wholeCells = neighbors.filter(cell => entry.before[cell] === UNK)
      .sort((a, b) => a - b);
    const whole = {
      cells: wholeCells,
      side: 'exact',
      value: clue.value - knownFlags.length,
    };
    if (whole.value !== 1 || whole.cells.length < 2 ||
        !whole.cells.includes(proof.target.cell) || !same(whole, source.bound))
      fail('唯一交集收尾的授权线索无法独立重算出恰有 1 颗雷的 source 格组');

    const propRef = { kind: 'prop', scope: 'root', id: separator.claimId };
    if (!same(step.premises[1], propRef))
      fail('唯一交集收尾的第二个前提必须是刚发表的分隔结论');
    const firstPremise = entry.premises[0];
    if (!fields(firstPremise, ['ref', 'prop', 'fact']) ||
        !same(firstPremise.ref, clueRef) || firstPremise.prop !== null ||
        !same(firstPremise.fact, whole))
      fail('唯一交集收尾的授权线索前提与独立重算不符');
    const secondPremise = entry.premises[1];
    const countProp = { theory: 'count', body: separator.cutBody };
    if (!fields(secondPremise, ['ref', 'prop', 'fact']) ||
        !same(secondPremise.ref, propRef) ||
        !same(secondPremise.prop, countProp) ||
        !same(secondPremise.fact, separator.cutBody))
      fail('唯一交集收尾没有把分隔步骤的单格 cut 当作第二个前提');

    const expectedReads = [], readSeen = new Set();
    for (const cell of neighbors)
      if (entry.before[cell] !== UNK && !readSeen.has(cell)) {
        readSeen.add(cell);
        expectedReads.push({ cell, val: entry.before[cell] });
      }
    if (!Array.isArray(entry.reads) || !same(entry.reads, expectedReads))
      fail('唯一交集收尾读取的已知格与授权线索当前盘面不符');

    const wanted = whole.cells.map(cell =>
      ({ cell, val: cell === proof.target.cell ? MINE : SAFE }));
    if (!Array.isArray(step.claims) || step.claims.length !== wanted.length)
      fail('唯一交集收尾的额外结论必须恰好补完 source 剩余全部未知格');
    const expectedFacts = [], claims = [], usedIds = new Set([separator.claimId]);
    for (let at = 0; at < wanted.length; at++) {
      const raw = step.claims[at], item = wanted[at];
      const prop = raw?.prop;
      if (!fields(raw, ['id', 'prop']) || !Number.isSafeInteger(raw.id) ||
          raw.id < 1 || usedIds.has(raw.id) ||
          !fields(prop, ['theory', 'body']) || prop.theory !== 'bool' ||
          !fields(prop.body, ['cell', 'val']) || prop.body.cell !== item.cell ||
          prop.body.val !== item.val)
        fail('唯一交集收尾含有缺失、额外或顺序不符的格结论');
      usedIds.add(raw.id);
      const fact = { kind: 'prop', id: raw.id, scope: 'root', content: prop };
      expectedFacts.push(fact);
      claims.push({
        cell: item.cell, val: item.val, id: raw.id,
        prop: { theory: 'bool', body: { cell: item.cell, val: item.val } },
      });
    }
    if (!Array.isArray(entry.facts) || !same(entry.facts, expectedFacts))
      fail('唯一交集收尾发表的事实与逐格结论不符');

    const expectedAfter = Array.from(entry.before);
    for (const item of wanted) {
      if (expectedAfter[item.cell] !== UNK)
        fail('唯一交集收尾的结论格在步骤前不是未知格');
      expectedAfter[item.cell] = item.val;
    }
    if (!same(entry.before, separator.entry.after) ||
        !same(entry.after, expectedAfter))
      fail('唯一交集收尾必须只把目标写成雷，并把该 source 的其余未知格全部写成空');

    return {
      kind: 'unique', index, entry, ref: clueRef, clue: { ...clue },
      source, whole, part: { cells: [proof.target.cell], side: 'min', value: 1 },
      conclusions: wanted, claims, target: proof.target.cell,
    };
  }

  const ENTRY_FIELDS = ['index', 'step', 'scope', 'version', 'before', 'after',
    'premises', 'reads', 'refs', 'facts', 'provider', 'variant', 'trust', 'children'];
  const factKey = (kind, id) => kind + ':' + id;
  const countBodyKey = body =>
    JSON.stringify([body.cells, body.side, body.value]);

  function canonicalCountRef(ref) {
    return fields(ref, ['kind', 'scope', 'id']) &&
      (ref.kind === 'bound' || ref.kind === 'prop') &&
      ref.scope === 'root' && Number.isSafeInteger(ref.id) && ref.id >= 1;
  }

  function countBodyShape(body, n) {
    if (!fields(body, ['cells', 'side', 'value']) ||
        !strictCells(body.cells, n) ||
        !['min', 'max', 'exact'].includes(body.side) ||
        !Number.isInteger(body.value) ||
        body.value < 0 || body.value > body.cells.length)
      return null;
    return { cells: body.cells.slice(), side: body.side, value: body.value };
  }

  function checkEntryShell(entry, index, before, after, provider, variant) {
    if (!plain(entry) || !fields(entry, ENTRY_FIELDS) ||
        entry.index !== index || entry.scope !== 'root' || entry.version !== 2 ||
        !same(entry.before, before) || !same(entry.after, after) ||
        !Array.isArray(entry.premises) || !Array.isArray(entry.reads) ||
        !Array.isArray(entry.refs) || !Array.isArray(entry.facts) ||
        !Array.isArray(entry.children) || entry.children.length ||
        entry.provider !== provider || entry.variant !== variant ||
        entry.trust !== 'atomic')
      fail(`第 ${index + 1} 步的完整重放记录格式或角色不符`);
  }

  function takeBoundId(ctx, id, index) {
    if (id !== ctx.nextBound)
      fail(`第 ${index + 1} 步的 bound 编号不连续`);
    ctx.nextBound++;
  }

  function takePropId(ctx, id, index) {
    if (id !== ctx.nextProp)
      fail(`第 ${index + 1} 步的 prop 编号不连续`);
    ctx.nextProp++;
  }

  function registerFact(ctx, record, index) {
    const key = factKey(record.kind, record.id);
    if (ctx.facts.has(key))
      fail(`第 ${index + 1} 步重复发表事实 ${key}`);
    ctx.facts.set(key, record);
  }

  function inspectTotalSource(entry, index, ctx) {
    const { proof, initial } = ctx.replay;
    const n = ctx.n, step = entry.step;
    if (!fields(step, ['kind', 'id', 'bound', 'rule']) ||
        step.kind !== 'bound' || step.id !== 1 ||
        !fields(step.rule, ['type', 'from']) || step.rule.type !== SOURCE ||
        !Array.isArray(step.rule.from) || step.rule.from.length !== 1 ||
        !same(step.rule.from[0], { kind: 'total' }))
      fail('必经链必须从总雷数 source 开始');
    const bound = countBodyShape(step.bound, n);
    const expectedCells = initial.flatMap((value, cell) => value === UNK ? [cell] : []);
    const initialFlags = initial.filter(value => value === MINE).length;
    const expectedValue = proof.total - initialFlags;
    if (!bound || !sameCells(bound.cells, expectedCells) ||
        bound.side !== 'exact' || bound.value !== expectedValue || expectedValue < 1)
      fail('总雷数 source 无法从 rows、盘面旗和 total 独立重算');
    const ref = { kind: 'total' };
    const expectedFact = { cells: expectedCells.slice(), side: 'exact', value: expectedValue };
    const expectedReads = expectedCells.map(cell => ({ cell, val: initial[cell] }));
    for (let cell = 0; cell < n; cell++)
      if (initial[cell] !== UNK)
        expectedReads.push({ cell, val: initial[cell] });
    checkEntryShell(entry, index, initial, initial, 'count', SOURCE);
    if (!same(step.bound, expectedFact) ||
        !same(entry.refs, [ref]) ||
        !same(entry.premises, [{ ref, fact: expectedFact }]) ||
        !same(entry.reads, expectedReads) ||
        !same(entry.facts, [{
          kind: 'bound', id: 1, scope: 'root', content: expectedFact,
        }]))
      fail('总雷数 source 的完整重放字段与独立重算不符');
    takeBoundId(ctx, step.id, index);
    const record = {
      kind: 'bound', id: 1, ref: { kind: 'bound', scope: 'root', id: 1 },
      body: expectedFact, entry, index, op: 'source-total',
      initialFlags,
    };
    registerFact(ctx, record, index);
    return record;
  }

  function inspectReduceKnown(entry, index, ctx) {
    const before = entry.before, step = entry.step, n = ctx.n;
    if (!fields(step, ['kind', 'id', 'bound', 'rule']) ||
        step.kind !== 'bound' || !Number.isSafeInteger(step.id) || step.id < 1 ||
        !fields(step.rule, ['type', 'from']) || step.rule.type !== REDUCE ||
        !Array.isArray(step.rule.from) || step.rule.from.length !== 1 ||
        !canonicalCountRef(step.rule.from[0]))
      fail(`第 ${index + 1} 步不是规范的 reduce-known 计数准备`);
    const ref = step.rule.from[0];
    const parent = ctx.facts.get(factKey(ref.kind, ref.id));
    if (!parent)
      fail(`第 ${index + 1} 步的 reduce-known 引用了尚未发表的计数事实`);
    const cells = parent.body.cells.filter(cell => before[cell] === UNK);
    const known = parent.body.cells.filter(cell => before[cell] === MINE).length;
    const remaining = parent.body.value - known;
    const conflict = parent.body.side === 'exact'
      ? remaining < 0 || remaining > cells.length
      : parent.body.side === 'min'
        ? remaining > cells.length
        : remaining < 0;
    const value = parent.body.side === 'min' ? Math.max(0, remaining)
      : parent.body.side === 'max' ? Math.min(cells.length, remaining)
        : remaining;
    const expected = conflict || !cells.length
      ? null : { cells, side: parent.body.side, value };
    const actual = countBodyShape(step.bound, n);
    if (!expected || !actual || !same(actual, expected) ||
        countBodyKey(actual) === countBodyKey(parent.body))
      fail(`第 ${index + 1} 步的 reduce-known 不能从父计数和当前盘面独立重算`);
    const expectedFact = actual;
    const reads = parent.body.cells.map(cell => ({ cell, val: before[cell] }));
    checkEntryShell(entry, index, before, before, 'count', REDUCE);
    if (!same(entry.refs, [ref]) ||
        !same(entry.premises, [{ ref, fact: parent.body }]) ||
        !same(entry.reads, reads) ||
        !same(entry.facts, [{
          kind: 'bound', id: step.id, scope: 'root', content: expectedFact,
        }]))
      fail(`第 ${index + 1} 步的 reduce-known 重放字段不符`);
    takeBoundId(ctx, step.id, index);
    const record = {
      kind: 'bound', id: step.id,
      ref: { kind: 'bound', scope: 'root', id: step.id },
      body: expectedFact, entry, index, op: 'reduce-known', parent: parent.ref,
    };
    registerFact(ctx, record, index);
    return record;
  }

  function rawCountHolds(body, before) {
    const known = body.cells.filter(cell => before[cell] === MINE).length;
    const unknown = body.cells.filter(cell => before[cell] === UNK).length;
    if (body.side === 'exact')
      return known <= body.value && body.value <= known + unknown;
    if (body.side === 'min')
      return body.value <= known + unknown;
    return known <= body.value;
  }

  function reachable(starts, before, orth, blocked) {
    const seen = new Set(starts), queue = starts.slice();
    for (let at = 0; at < queue.length; at++) {
      const cell = queue[at];
      for (const neighbor of orth[cell]) {
        if (blocked.has(neighbor) || before[neighbor] === SAFE ||
            seen.has(neighbor))
          continue;
        seen.add(neighbor);
        queue.push(neighbor);
      }
    }
    return seen;
  }

  function inspectRequiredSeparator(entry, index, ctx) {
    const { proof } = ctx.replay;
    const before = entry.before, step = entry.step, n = ctx.n;
    if (!fields(step, ['kind', 'op', 'premises', 'args', 'claims', 'children']) ||
        step.kind !== 'operator' || step.op !== OP ||
        !plain(step.args) || Reflect.ownKeys(step.args).length ||
        !Array.isArray(step.children) || step.children.length ||
        !Array.isArray(step.premises) || step.premises.length !== 2 ||
        !Array.isArray(step.claims) || step.claims.length !== 1)
      fail(`第 ${index + 1} 步不是平直两前提的 [S] 四邻分隔`);
    const claim = step.claims[0];
    if (!fields(claim, ['id', 'prop']) ||
        !Number.isSafeInteger(claim.id) || claim.id < 1 ||
        !fields(claim.prop, ['theory', 'body']) ||
        claim.prop.theory !== 'count')
      fail(`第 ${index + 1} 步的 cut 结论不是计数事实`);
    const cutBody = countBodyShape(claim.prop.body, n);
    if (!cutBody || cutBody.side !== 'min' || cutBody.value !== 1 ||
        cutBody.cells.length !== 1)
      fail(`第 ${index + 1} 步的 cut 不是单格至少一雷`);
    const cut = cutBody.cells[0];
    if (before[cut] !== UNK)
      fail(`第 ${index + 1} 步的 cut 在当前盘面已不是未知格`);
    if (!Array.isArray(entry.refs) || !same(entry.refs, step.premises) ||
        !Array.isArray(entry.premises) || entry.premises.length !== 2)
      fail(`第 ${index + 1} 步的 refs 或 premises 与声明不符`);

    const sides = [];
    for (let sideIndex = 0; sideIndex < 2; sideIndex++) {
      const ref = step.premises[sideIndex];
      const tracePremise = entry.premises[sideIndex];
      if (!fields(tracePremise, ['ref', 'prop', 'fact']) ||
          !same(tracePremise.ref, ref))
        fail(`第 ${index + 1} 步第 ${sideIndex + 1} 个前提的引用不符`);
      if (fields(ref, ['kind', 'cell']) && ref.kind === 'flag') {
        if (!validCell(ref.cell, n) || before[ref.cell] !== MINE)
          fail(`第 ${index + 1} 步的旗前提不是当前盘面的旗`);
        const fact = { cells: [ref.cell], side: 'min', value: 1 };
        if (tracePremise.prop !== null || !same(tracePremise.fact, fact))
          fail(`第 ${index + 1} 步的旗前提事实不符`);
        sides.push({
          kind: 'flag', ref, body: fact, cells: [ref.cell],
          knownMines: [ref.cell], unknown: [],
        });
        continue;
      }
      if (!canonicalCountRef(ref))
        fail(`第 ${index + 1} 步只接受计数事实或旗作为两侧前提`);
      const factRecord = ctx.facts.get(factKey(ref.kind, ref.id));
      if (!factRecord)
        fail(`第 ${index + 1} 步引用了尚未发表的计数事实`);
      const body = factRecord.body;
      if (!rawCountHolds(body, before))
        fail(`第 ${index + 1} 步的计数前提在当前盘面不成立`);
      const cells = body.cells.filter(cell => before[cell] !== SAFE);
      const knownMines = cells.filter(cell => before[cell] === MINE);
      const unknown = cells.filter(cell => before[cell] === UNK);
      const lower = body.side === 'max'
        ? knownMines.length : Math.max(knownMines.length, body.value);
      if (lower < 1 || !cells.length)
        fail(`第 ${index + 1} 步的计数前提不能保证这一侧仍有雷`);
      const prop = { theory: 'count', body };
      if (!same(tracePremise.prop, prop) || !same(tracePremise.fact, body))
        fail(`第 ${index + 1} 步的计数前提事实不符`);
      sides.push({
        kind: 'count', ref, body, cells, knownMines, unknown,
        factRecord,
      });
    }

    const withoutCut = new Set([cut]);
    const leftRest = sides[0].cells.filter(cell => cell !== cut);
    const rightRest = sides[1].cells.filter(cell => cell !== cut);
    if (!leftRest.length || !rightRest.length)
      fail(`第 ${index + 1} 步去掉 cut 后有一侧没有可连接格`);
    const separated = reachable(leftRest, before, ctx.orth, withoutCut);
    if (rightRest.some(cell => separated.has(cell)))
      fail(`第 ${index + 1} 步去掉 cut 后两侧仍然四邻相通`);
    const joined = reachable(leftRest, before, ctx.orth, new Set());
    if (!joined.has(cut) || !rightRest.some(cell => joined.has(cell)))
      fail(`第 ${index + 1} 步的 cut 并不是接通两侧的必经格`);

    const expectedReads = [];
    for (let cell = 0; cell < n; cell++)
      if (before[cell] !== UNK)
        expectedReads.push({ cell, val: before[cell] });
    checkEntryShell(entry, index, before, before, 'composition', OP);
    const expectedFact = {
      kind: 'prop', id: claim.id, scope: 'root', content: claim.prop,
    };
    if (!same(entry.reads, expectedReads) ||
        !same(entry.facts, [expectedFact]))
      fail(`第 ${index + 1} 步的完整读取或发表事实不符`);
    takePropId(ctx, claim.id, index);
    const record = {
      kind: 'prop', id: claim.id,
      ref: { kind: 'prop', scope: 'root', id: claim.id },
      body: { ...cutBody, cells: cutBody.cells.slice() },
      entry, index, op: 'separator',
    };
    registerFact(ctx, record, index);
    return {
      index, entry, record, claimId: claim.id, cut: [cut], cutBody,
      sides, target: proof.target.cell,
    };
  }

  function inspectRequiredFill(entry, index, separator, ctx) {
    const before = entry.before, step = entry.step;
    const ref = { kind: 'prop', scope: 'root', id: separator.claimId };
    if (!fields(step, ['kind', 'rule', 'conclusions']) ||
        step.kind !== 'derive' || !fields(step.rule, ['type', 'from']) ||
        step.rule.type !== FILL || !same(step.rule.from, ref) ||
        !Array.isArray(step.conclusions) || step.conclusions.length !== 1 ||
        !fields(step.conclusions[0], ['cell', 'val']) ||
        step.conclusions[0].cell !== separator.cut[0] ||
        step.conclusions[0].val !== MINE)
      fail(`第 ${index + 1} 步不是只写定刚得 cut 的 count-fill`);
    const expectedAfter = Array.from(before);
    expectedAfter[separator.cut[0]] = MINE;
    checkEntryShell(entry, index, before, expectedAfter, 'count', FILL);
    if (!same(entry.refs, [ref]) ||
        !same(entry.premises, [{ ref, fact: separator.cutBody }]) ||
        !same(entry.reads, [{ cell: separator.cut[0], val: UNK }]) ||
        !same(entry.facts, []) ||
        !same(entry.before, separator.entry.after))
      fail(`第 ${index + 1} 步 count-fill 的完整重放字段不符`);
    return {
      index, entry, ref, target: separator.cut[0],
      conclusions: [{ cell: separator.cut[0], val: MINE }],
    };
  }

  function inspectPartnerCover(entry, index, ctx) {
    const { proof } = ctx.replay;
    const before = entry.before, step = entry.step, n = ctx.n;
    if (!fields(step, ['kind', 'op', 'premises', 'args', 'claims', 'children']) ||
        step.kind !== 'operator' || step.op !== COVER ||
        !plain(step.args) || Reflect.ownKeys(step.args).length ||
        !Array.isArray(step.children) || step.children.length ||
        !Array.isArray(step.premises) || !step.premises.length ||
        !Array.isArray(step.claims) || step.claims.length !== 1)
      fail(`第 ${index + 1} 步不是平直的 partner-cover 收尾`);
    const claim = step.claims[0];
    if (!fields(claim, ['id', 'prop']) ||
        !Number.isSafeInteger(claim.id) || claim.id < 1 ||
        !fields(claim.prop, ['theory', 'body']) || claim.prop.theory !== 'bool' ||
        !fields(claim.prop.body, ['cell', 'val']) ||
        claim.prop.body.cell !== proof.target.cell ||
        claim.prop.body.val !== SAFE)
      fail(`第 ${index + 1} 步的结论不是目标格为空`);
    if (before[proof.target.cell] !== UNK)
      fail(`第 ${index + 1} 步的目标格在结论前已不是未知格`);

    const sources = [];
    for (const ref of step.premises) {
      if (!canonicalCountRef(ref))
        fail(`第 ${index + 1} 步的 partner-cover 前提不是计数事实`);
      const factRecord = ctx.facts.get(factKey(ref.kind, ref.id));
      if (!factRecord || sources.some(source => same(source.ref, ref)))
        fail(`第 ${index + 1} 步的 partner-cover 前提缺失、越权或重复`);
      const body = factRecord.body;
      if ((body.side !== 'exact' && body.side !== 'max') ||
          !rawCountHolds(body, before))
        fail(`第 ${index + 1} 步的 partner-cover 计数来源类型或盘面不符`);
      const known = body.cells.filter(cell => before[cell] === MINE).length;
      const remaining = body.value - known;
      if (remaining < 0 || remaining > 1)
        fail(`第 ${index + 1} 步的计数来源并非至多剩一颗未定雷`);
      sources.push({
        ref, body, factRecord, known, remaining,
        cellSet: new Set(body.cells), used: false,
      });
    }

    const orth = ctx.orth[proof.target.cell].slice().sort((a, b) => a - b);
    if (orth.some(cell => before[cell] === MINE))
      fail(`第 ${index + 1} 步的目标已有一颗确定的雷邻`);
    const partners = orth.filter(cell => before[cell] === UNK);
    if (!partners.length)
      fail(`第 ${index + 1} 步的目标没有未定四邻可核对 partner-cover`);
    const covers = [];
    for (const partner of partners) {
      const source = sources.find(item =>
        item.cellSet.has(proof.target.cell) && item.cellSet.has(partner));
      if (!source)
        fail(`第 ${index + 1} 步有未定四邻不受任何所列计数来源约束`);
      source.used = true;
      covers.push({ partner, source: source.ref });
    }
    if (sources.some(source => !source.used))
      fail(`第 ${index + 1} 步含有未参与覆盖任何四邻的多余计数前提`);

    const expectedReadCells = new Set([proof.target.cell, ...orth]);
    for (const source of sources)
      for (const cell of source.body.cells) expectedReadCells.add(cell);
    const expectedReads = sorted(expectedReadCells)
      .filter(cell => before[cell] !== UNK)
      .map(cell => ({ cell, val: before[cell] }));
    const expectedAfter = Array.from(before);
    expectedAfter[proof.target.cell] = SAFE;
    checkEntryShell(entry, index, before, expectedAfter, 'composition', COVER);
    const expectedFacts = [{
      kind: 'prop', id: claim.id, scope: 'root', content: claim.prop,
    }];
    if (!Array.isArray(entry.refs) || !same(entry.refs, step.premises) ||
        !Array.isArray(entry.premises) || entry.premises.length !== sources.length ||
        !same(entry.reads, expectedReads) || !same(entry.facts, expectedFacts))
      fail(`第 ${index + 1} 步 partner-cover 的完整重放字段不符`);
    for (let at = 0; at < sources.length; at++) {
      const source = sources[at], premise = entry.premises[at];
      if (!fields(premise, ['ref', 'prop', 'fact']) ||
          !same(premise.ref, source.ref) ||
          !same(premise.prop, { theory: 'count', body: source.body }) ||
          !same(premise.fact, source.body))
        fail(`第 ${index + 1} 步 partner-cover 的第 ${at + 1} 个前提不符`);
    }
    takePropId(ctx, claim.id, index);
    return {
      index, entry, claimId: claim.id, claim: claim.prop, target: proof.target.cell,
      orth, partners, sources, covers,
    };
  }

  function inspectRequiredChain(replay) {
    const { proof, entries, initial } = replay;
    const N = proof.N, n = N * N;
    const ctx = {
      replay, N, n, initial, orth: orthAdjacency(N),
      facts: new Map(), nextBound: 1, nextProp: 1,
    };
    const source = inspectTotalSource(entries[0], 0, ctx);
    const cardModels = [];
    for (const unit of replay.shape.units) {
      const reductions = unit.reductions.map(index =>
        inspectReduceKnown(entries[index], index, ctx));
      const separator = inspectRequiredSeparator(
        entries[unit.separatorIndex], unit.separatorIndex, ctx);
      if (reductions.length) {
        const last = reductions.at(-1);
        if (!separator.sides.some(side =>
          side.kind === 'count' && same(side.ref, last.ref)))
          fail('reduce-known 产生的中间计数没有进入紧接着的分隔步骤');
      }
      const fill = inspectRequiredFill(
        entries[unit.fillIndex], unit.fillIndex, separator, ctx);
      const before = entries[unit.indices[0]].before;
      const sides = separator.sides.map(side => {
        const known = side.cells.filter(cell => before[cell] === MINE);
        if (known.length)
          return { ...side, displayKind: 'known', displayCells: known };
        const displayCells = side.cells.filter(cell =>
          cell !== separator.cut[0] && before[cell] === UNK);
        if (!displayCells.length)
          fail('分隔一侧既没有确定的雷，也没有可指出的未定格');
        return {
          ...side, displayKind: 'unknown', displayCells,
          includesCut: side.cells.includes(separator.cut[0]),
        };
      });
      const groupSides = sides.filter(side =>
        side.displayKind === 'unknown' && side.displayCells.length > 1);
      const colorGroups = groupSides.map((side, colorIndex) => ({
        cells: side.displayCells.slice(), color: COLORS[colorIndex],
      }));
      for (let i = 0; i < colorGroups.length; i++)
        for (let j = i + 1; j < colorGroups.length; j++)
          if (colorGroups[i].cells.some(cell =>
            colorGroups[j].cells.includes(cell)))
            fail('分隔两侧的多格区域发生重叠，无法清楚分色');
      if (colorGroups.length > COLORS.length)
        fail('分隔卡使用的色区超过可读上限');
      const singles = unique([
        separator.cut[0],
        ...sides
          .filter(side => side.displayKind === 'unknown' &&
            side.displayCells.length === 1)
          .map(side => side.displayCells[0]),
      ]).sort((a, b) => a - b);
      cardModels.push({
        kind: 'cut', unit, reductions, separator, fill, sides,
        cut: separator.cut.slice(), colorGroups, singles,
        before: before.slice(), after: fill.entry.after.slice(),
        conclusions: fill.conclusions.map(item => ({ ...item })),
        entries: unit.indices.map(index => entries[index]),
        recordIndices: unit.indices.slice(),
        first: unit.first, source,
      });
    }
    const trailing = replay.shape.trailing.map(index =>
      inspectReduceKnown(entries[index], index, ctx));
    const cover = inspectPartnerCover(
      entries[replay.shape.coverIndex], replay.shape.coverIndex, ctx);
    if (trailing.length) {
      const last = trailing.at(-1);
      if (!cover.sources.some(source => same(source.ref, last.ref)))
        fail('末尾 reduce-known 产生的中间计数没有进入 partner-cover');
    }
    const finalIndices = [...replay.shape.trailing, replay.shape.coverIndex];
    const before = entries[finalIndices[0]].before;
    const residualGroups = [];
    for (const sourceItem of cover.sources) {
      const cells = sourceItem.body.cells.filter(cell =>
        before[cell] === UNK && cell !== proof.target.cell);
      if (!cells.length)
        fail('partner-cover 的计数来源没有可向读者说明的未定伙伴区域');
      if (!residualGroups.some(group => sameCells(group, cells)))
        residualGroups.push(cells);
    }
    for (let i = 0; i < residualGroups.length; i++)
      for (let j = i + 1; j < residualGroups.length; j++)
        if (residualGroups[i].some(cell => residualGroups[j].includes(cell)))
          fail('partner-cover 的多个未定区域重叠，无法逐区独立染色');
    const colorGroups = residualGroups
      .filter(cells => cells.length > 1)
      .map((cells, colorIndex) => ({
        cells: cells.slice(), color: COLORS[colorIndex],
      }));
    if (colorGroups.length > COLORS.length)
      fail('末张卡使用的色区超过可读上限');
    const singles = unique([
      proof.target.cell,
      ...residualGroups.filter(cells => cells.length === 1).map(cells => cells[0]),
    ]).sort((a, b) => a - b);
    cardModels.push({
      kind: 'cover', trailing, cover, residualGroups, colorGroups, singles,
      before: before.slice(), after: cover.entry.after.slice(),
      conclusions: [{ cell: proof.target.cell, val: SAFE }],
      entries: finalIndices.map(index => entries[index]),
      recordIndices: finalIndices.slice(),
      first: false, source,
    });
    const recordIndices = cardModels.flatMap(card => card.recordIndices);
    if (!sameCells(recordIndices, entries.map((_, index) => index)))
      fail('必经链卡片没有按原时序完整覆盖每个原子步骤各一次');
    return {
      chain: 'total-separator-fill-cover', N,
      target: { ...proof.target }, initial: initial.slice(),
      before: initial.slice(), after: Array.from(entries.at(-1).after),
      total: proof.total, initialFlags: source.initialFlags,
      source, cardModels, recordIndices, trace: replay.trace,
      cardCount: cardModels.length,
    };
  }

  function inspectChain(replay) {
    if (replay.shape.kind === 'required-path')
      return inspectRequiredChain(replay);
    const { proof, entries, initial } = replay;
    const kind = replay.shape.kind;
    const sourceCount = replay.shape.separatorIndex;
    const separatorIndex = replay.shape.separatorIndex;
    const finishIndex = replay.shape.separatorIndex + 1;
    if (entries.length !== finishIndex + 1)
      fail('完整链必须恰由 source…、分隔步骤与一个原子收尾组成');
    if (sourceCount < 1)
      fail('完整链至少需要一步 source 准备');
    const N = proof.N, n = N * N;
    const eightAdj = Core.buildAdj(N);
    const orth = orthAdjacency(N);
    const sources = [], sourcesById = new Map();
    for (let index = 0; index < separatorIndex; index++) {
      const source = inspectSource(entries[index], index, replay, eightAdj);
      if (sourcesById.has(source.id))
        fail('source 计数编号重复');
      sourcesById.set(source.id, source);
      sources.push(source);
    }
    const separator = inspectSeparator(entries[separatorIndex], separatorIndex,
      replay, sourcesById, orth, kind);
    const finish = kind === 'fill'
      ? inspectFill(entries[finishIndex], finishIndex, separator, replay)
      : inspectUnique(entries[finishIndex], finishIndex, separator,
        replay, eightAdj);
    if (!same(separator.cut, [finish.target]) ||
        finish.target !== proof.target.cell || proof.target.value !== MINE)
      fail('cut、收尾与目标格不一致');
    if (separator.entry.after !== undefined &&
        !same(separator.entry.before, separator.entry.after))
      fail('分隔步骤本身不得改变盘面');

    const recordIndices = entries.map((_, index) => index);
    const displaySides = separator.sides.map(side => {
      const hasTarget = side.cells.includes(proof.target.cell);
      return {
        ...side,
        hasTarget,
        displayCells: kind === 'unique' && hasTarget
          ? side.cells.filter(cell => cell !== proof.target.cell)
          : side.cells.slice(),
      };
    });
    const targetDisplaySide = displaySides.find(side => side.hasTarget);
    if (kind === 'unique' &&
        (!targetDisplaySide || !targetDisplaySide.displayCells.length))
      fail('唯一交集收尾必须留下可向读者说明的 source 剩余未知格');
    const multiGroups = displaySides
      .filter(side => side.displayCells.length > 1)
      .map(side => side.displayCells.slice().sort((a, b) => a - b))
      .filter((cells, index, all) =>
        all.findIndex(other => sameCells(other, cells)) === index);
    const colorGroups = multiGroups.map((cells, index) => ({
      cells: cells.slice(),
      color: COLORS[index % COLORS.length],
    }));
    if (colorGroups.some(group => !group.cells.length) ||
        colorGroups.some((group, index) => colorGroups.slice(index + 1)
          .some(other => group.cells.some(cell => other.cells.includes(cell)))))
      fail('多个多格区域不能重叠，否则无法清楚分色');
    const allDisplayCells = displaySides.flatMap(side => side.displayCells);
    if (kind === 'unique' && finish.conclusions.some(item =>
      item.cell !== finish.target && !allDisplayCells.includes(item.cell)))
      fail('唯一交集收尾推出的安全格没有进入卡面区域或单格说明');
    return {
      chain: kind === 'fill' ? 'source-separator-fill' : 'source-separator-unique',
      N, target: { ...proof.target }, before: initial.slice(),
      after: Array.from(entries.at(-1).after),
      sources, sides: separator.sides, displaySides, cut: separator.cut.slice(),
      sourceCount, separatorIndex, finishIndex,
      recordIndices, finish, separator, multiGroups, colorGroups,
      fill: kind === 'fill' ? finish : null,
      unique: kind === 'unique' ? finish : null,
      steps: entries.map((entry, index) => ({
        index,
        op: entry.step.op || entry.step.rule?.type,
      })),
      trace: replay.trace,
    };
  }

  function modelColors(model) {
    const colors = new Map();
    for (const group of model.colorGroups)
      for (const cell of group.cells)
        colors.set(cell, group.color);
    return colors;
  }

  function groupRef(api, cells) {
    return cells.length === 1
      ? api.cell(cells[0])
      : api.group(cells.slice());
  }

  function requiredCutContent(api, model, proof) {
    const cutRef = api.letter(model.cut[0]);
    const lines = [];
    if (model.first) {
      const flags = model.source.initialFlags
        ? `盘面上已有 ${model.source.initialFlags} 面旗`
        : '盘面上还没有插旗';
      lines.push(`全盘共有 ${proof.total} 颗雷；${flags}，未翻开的格中还要放 ${model.source.body.value} 颗雷。`);
    }
    const sideCore = side => {
      if (side.displayKind === 'known')
        return side.kind === 'flag' ? '已插着一面旗' : '已经有确定的雷';
      const ref = groupRef(api, side.displayCells);
      const known = side.body.cells.filter(cell =>
        model.separator.entry.before[cell] === MINE).length;
      const remaining = side.body.value - known;
      const amount = side.body.side === 'exact'
        ? `还要放 ${remaining} 颗雷`
        : '还要放雷';
      return side.includesCut
        ? `${ref}连同${cutRef}${amount}`
        : `${ref}里${amount}`;
    };
    if (model.reductions.length) {
      const reducedRef = model.reductions.at(-1).ref;
      const reducedIndex = model.sides.findIndex(side =>
        side.kind === 'count' && same(side.ref, reducedRef));
      const otherIndex = 1 - reducedIndex;
      lines.push(`从先前那组计数里去掉已经确定的雷后，${sideCore(model.sides[reducedIndex])}。另一侧${sideCore(model.sides[otherIndex])}。`);
    } else {
      lines.push(`一侧${sideCore(model.sides[0])}，另一侧${sideCore(model.sides[1])}。`);
    }
    lines.push(
      '按 [S]，所有雷沿上下左右连成一条不分支的路径；斜角相邻不能接上，已知安全格（翻开的数字格和空格）不能放雷。',
      `去掉${cutRef}后，两侧不再四邻相通；把${cutRef}放回去才会接通。连接两侧的每条雷路都必须经过${cutRef}，雷路上的格都要放雷。`,
      `四邻分隔的通用说明见${api.wiki('s-four-neighbor-separator', '两片含雷时唯一跨边必经')}。`);
    return { title: `${cutRef}是雷`, text: lines };
  }

  function requiredCoverContent(api, model, proof) {
    const targetRef = api.letter(proof.target.cell);
    const knownMines = model.before.filter(value => value === MINE).length;
    const lines = [
      `全盘共有 ${proof.total} 颗雷；当前盘面已经确定了 ${knownMines} 颗雷，未翻开的格中还要放 ${proof.total - knownMines} 颗雷。`,
    ];
    for (const cells of model.residualGroups) {
      const ref = groupRef(api, cells);
      lines.push(`从前面那组计数里去掉已经确定的雷后，${targetRef}和${ref}合起来至多只剩一颗雷。`);
    }
    lines.push(
      `${targetRef}的每一个未定四邻，都与${targetRef}落在上述某个至多一颗雷的格组里，因此${targetRef}与任何相邻候选都不能同时是雷；${targetRef}周围也没有已经确定的雷。`,
      `按 [S]，每颗雷都要上下左右紧挨着另一颗雷，斜角相邻不能代替；所以${targetRef}这一格不能放雷。`,
      `这条关系见${api.wiki('mine-neighbor-cover', '不能与任何正交邻格同时为雷的格为空')}。`);
    return { title: `${targetRef}为空`, text: lines };
  }

  function normalizeGroups(groups) {
    return (groups || [])
      .map(cells => sorted(cells))
      .sort((a, b) => a.join(',').localeCompare(b.join(',')));
  }

  function assertRequiredCard(card, model, proof) {
    if (!card || !same(card.recordIndices, model.recordIndices) ||
        !same(card.before, model.before) || !same(card.after, model.after) ||
        card.scope !== 'root' || card.role !== 'derive' ||
        card.opts.targetCell !== proof.target.cell)
      fail('必经链卡片的记录范围、盘面状态或作用域不符');
    const expectedNew = sorted(model.conclusions.map(item => item.cell));
    const actualNew = card.opts.newCells ? sorted(card.opts.newCells) : [];
    if (!sameCells(actualNew, expectedNew))
      fail('必经链卡片没有写定该卡结论中的全部格子');
    const expectedGroups = normalizeGroups(model.colorGroups.map(group => group.cells));
    const actualGroups = normalizeGroups(card.references.groups);
    if (!same(expectedGroups, actualGroups))
      fail('必经链卡片的多格色区必须逐一用 api.group 引用');
    const expectedSingles = sorted(model.singles);
    const actualSingles = sorted(card.references.singles || []);
    const letterCells = sorted(card.opts.letters.keys());
    if (!sameCells(expectedSingles, actualSingles) ||
        !sameCells(expectedSingles, letterCells))
      fail('必经链卡片只能给真正引用的单格添加字母');
    if (letterCells.some(cell => card.before[cell] !== UNK))
      fail('必经链卡片不得给已经确定的旗、雷或安全格逐格添加字母');
    const labels = [...card.opts.letters.values()];
    if (new Set(labels).size !== labels.length)
      fail('同一张必经链卡出现重复字母');
    if (card.references.clues?.length)
      fail('总雷数必经链不得引用数字线索');

    const expectedColors = new Map();
    for (const group of model.colorGroups)
      for (const cell of group.cells)
        expectedColors.set(cell, group.color);
    if (card.opts.regionColors.size !== expectedColors.size ||
        [...expectedColors].some(([cell, color]) =>
          card.opts.regionColors.get(cell) !== color) ||
        new Set(card.opts.regionColors.values()).size > COLORS.length)
      fail('必经链卡片的多格染色范围与模型不符');
    for (const cell of expectedColors.keys())
      if (card.before[cell] !== UNK)
        fail('必经链卡片不得给已经确定的格染色');

    const title = plainText(card.title), body = plainText(card.text);
    const allText = `${title} ${body}`;
    if (BANNED.test(allText) || ARITHMETIC.test(allText) || allText.includes('八邻'))
      fail('必经链卡面含内部名、算式、分类枚举或错误读法');
    if (body.includes(title))
      fail('必经链正文不应在分组句后再重复标题结论');
    const wikiAnchor = model.kind === 'cut'
      ? 's-four-neighbor-separator' : 'mine-neighbor-cover';
    if (!allText.includes('[S]') || !allText.includes('上下左右') ||
        !allText.includes('斜角') ||
        !String(card.text).includes('proof-wiki.html#' + wikiAnchor) ||
        String(card.text).includes('#conn-separator'))
      fail('必经链卡片必须解释 [S] 四邻连法并链接该步对应的 Wiki 条目');
    if (model.kind === 'cut') {
      const letter = card.opts.letters.get(model.cut[0]);
      if (!letter || title !== `${letter}是雷`)
        fail('必经卡的标题必须直接写 cut 字母是雷');
      if (!allText.includes('不分支') || !allText.includes('已知安全格') ||
          !allText.includes('不能放雷') || !allText.includes('必须经过') ||
          !body.includes(letter))
        fail('必经卡没有说明安全格挡路和 cut 是唯一必经格');
      if (/至少/.test(allText))
        fail('必经卡不应重复单独的至少一雷中间卡');
    } else {
      const letter = card.opts.letters.get(proof.target.cell);
      if (letter !== 'A' || title !== 'A为空')
        fail('最后一张卡必须直接用 A为空 作标题');
      if (!allText.includes('至多只剩一颗雷') ||
          !allText.includes('每一个未定四邻') ||
          !allText.includes('不能同时是雷') ||
          !allText.includes('没有已经确定的雷'))
        fail('最后一张 A 卡没有逐步解释伙伴覆盖为何排除相邻雷');
    }
  }

  function chainCardContent(api, model) {
    const targetRef = api.letter(model.target.cell);
    const clueRefs = new Map(), cellRefs = new Map();
    const clueRef = cell => {
      if (!clueRefs.has(cell)) clueRefs.set(cell, api.clue(cell));
      return clueRefs.get(cell);
    };
    const cellsRef = cells => {
      const key = cells.join(',');
      if (!cellRefs.has(key)) {
        cellRefs.set(key, cells.length === 1
          ? api.letter(cells[0])
          : api.group(cells.slice()));
      }
      return cellRefs.get(key);
    };
    const sideLines = [];
    for (const side of model.displaySides) {
      if (side.kind === 'flag') {
        const name = cellsRef(side.cells);
        sideLines.push(`${name}是已知旗，已经是一颗雷。`);
        continue;
      }
      const source = side.source;
      const clue = clueRef(source.clue.cell);
      const fact = source.bound;
      const shown = side.hasTarget
        ? `${targetRef}和${cellsRef(side.displayCells)}`
        : cellsRef(side.cells);
      const joined = side.hasTarget ? `${shown}合起来` : shown;
      sideLines.push(source.knownFlags
        ? `由${clue}和它旁边已有的 ${source.knownFlags} 面旗，未翻开的${joined}恰有 ${fact.value} 颗雷。`
        : `由${clue}，未翻开的${joined}恰有 ${fact.value} 颗雷。`);
    }
    const finishLines = model.unique
      ? (() => {
        const source = model.unique.source;
        const clue = clueRef(source.clue.cell);
        const side = model.displaySides.find(item => item.hasTarget);
        const rest = cellsRef(side.displayCells);
        return [`同一条${clue}看到的这一颗雷就在${targetRef}上，所以${rest}${
          side.displayCells.length === 1 ? '为空' : '全为空'}。`];
      })()
      : [];
    const lines = [
      '按 [S]，所有雷沿上下左右连成一条不分支的路径；斜角相邻的两格不能接上。',
      ...sideLines,
      `已知安全格（翻开的数字格和空格）不能放雷；把它们挡开后，从一边沿上下左右逐格检查，连接两边的每条路都必须经过${targetRef}。`,
      `两边各有雷，按 [S] 必须由一条上下左右的雷路连起来；这条雷路必须经过${targetRef}，而雷路上的格都是雷。`,
      ...finishLines,
      `四邻分隔的通用说明见${api.wiki('s-four-neighbor-separator', '两片含雷时唯一跨边必经')}。`,
    ];
    return { title: `${targetRef}是雷`, text: lines };
  }

  function plainText(value) {
    return String(value)
      .replace(/<br\s*\/?>/gi, ' ')
      .replace(/<[^>]*>/g, '')
      .replace(/&lt;/g, '<').replace(/&gt;/g, '>').replace(/&amp;/g, '&')
      .replace(/\s+/g, ' ')
      .trim();
  }

  function assertChainCard(card, model) {
    if (!card || !same(card.recordIndices, model.recordIndices) ||
        !same(card.before, model.before) || !same(card.after, model.after) ||
        card.scope !== 'root' || card.role !== 'derive')
      fail('唯一结论卡没有完整覆盖 source→separator→收尾的前后状态与全部步骤');
    if (card.opts.targetCell !== model.target.cell)
      fail('结论卡目标格与证明目标不符');
    const expectedNewCells = sorted(model.finish.conclusions.map(item => item.cell));
    if (!same(card.opts.newCells ? sorted(card.opts.newCells) : [], expectedNewCells))
      fail('唯一结论卡没有写定收尾宣布的全部目标格与安全格');

    const expectedGroups = model.multiGroups;
    const actualGroups = (card.references.groups || []).map(sorted);
    if (actualGroups.length !== expectedGroups.length ||
        expectedGroups.some(group => !actualGroups.some(cells => sameCells(cells, group))))
      fail('多格集合必须逐一用 api.group 引用');
    const expectedSingles = unique([
      model.target.cell,
      ...model.displaySides
        .filter(side => side.displayCells.length === 1)
        .map(side => side.displayCells[0]),
    ]).sort((a, b) => a - b);
    const actualSingles = sorted(card.references.singles || []);
    const letterCells = sorted(card.opts.letters.keys());
    if (!sameCells(actualSingles, expectedSingles) ||
        !sameCells(letterCells, expectedSingles) ||
        card.opts.letters.get(model.target.cell) !== 'A')
      fail('单格结论、单格前提与单格字母 A 的身份不符');
    const labels = [...card.opts.letters.values()];
    if (new Set(labels).size !== labels.length)
      fail('同一张卡出现重复字母');
    for (const group of expectedGroups)
      for (const cell of group)
        if (cell !== model.target.cell && card.opts.letters.has(cell))
          fail('多格集合不应逐格添加字母');

    const expectedClues = unique(model.sources.map(source => source.clue.cell)).sort((a, b) => a - b);
    const actualClues = sorted(card.references.clues || []);
    if (!sameCells(actualClues, expectedClues) ||
        expectedClues.some(cell => card.opts.clueBadges.get(cell) === undefined))
      fail('授权数字线索没有逐一用序号徽标标出');

    const expectedColors = modelColors(model);
    if (card.opts.regionColors.size !== expectedColors.size ||
        [...expectedColors].some(([cell, color]) =>
          card.opts.regionColors.get(cell) !== color) ||
        new Set(card.opts.regionColors.values()).size > COLORS.length)
      fail('多格两侧没有按蓝区、橙区严格染色');

    const title = plainText(card.title);
    const body = plainText(card.text);
    const allText = `${title} ${body}`;
    if (title !== 'A是雷')
      fail('结论卡标题必须直接写 A是雷，不能再保留中间的至少一雷卡');
    if (BANNED.test(allText) || ARITHMETIC.test(allText))
      fail('卡面含内部名、抽象术语、算式或占位符');
    if (!allText.includes('[S]') || !allText.includes('上下左右') ||
        !allText.includes('不分支') || !allText.includes('斜角') ||
        !allText.includes('已知安全格') || !allText.includes('不能放雷') ||
        !allText.includes('挡开') || !allText.includes('必须经过'))
      fail('卡面没有用四邻、不分支、安全格挡路和必经格说明分隔');
    if (/A\s*至少/.test(allText) || allText.includes('八邻'))
      fail('单卡结论不应再写中间“A至少一雷”或使用八邻读法');
    if (body.includes('A是雷'))
      fail('正文不应在组句后重复标题结论');
    if (!String(card.text).includes('proof-wiki.html#s-four-neighbor-separator') ||
        String(card.text).includes('#conn-separator'))
      fail('卡面必须只引用 s-four-neighbor-separator Wiki 条目');
    if (model.unique) {
      const side = model.displaySides.find(item => item.hasTarget);
      const ending = side.displayCells.length === 1 ? '为空' : '全为空';
      if (!allText.includes('同一条线索') ||
          !allText.includes('这一颗雷就在A上') ||
          !allText.includes(ending))
        fail('唯一交集卡面必须说明同一线索已经在 A 上有这一颗雷，因此剩余格全为空');
    }
  }

  function renderRequiredPath(replay, options) {
    const proof = replay.proof;
    const analysis = inspectRequiredChain(replay);
    const writer = options.writer || View.createProofWriter(proof);
    const cards = [], items = [], colors = new Map();
    let number = Number.isInteger(options.number) ? options.number : 1;
    for (const model of analysis.cardModels) {
      const reserved = model.colorGroups.map(group => ({
        cells: group.cells.slice(), color: group.color,
      }));
      const cardNumber = number++;
      const card = writer.card({
        number: cardNumber,
        before: model.before.slice(),
        conclusions: model.conclusions.map(item => ({ ...item })),
        reserved,
        css: 'punified-card px-snake-separator-chain',
        describe: api => model.kind === 'cut'
          ? requiredCutContent(api, model, proof)
          : requiredCoverContent(api, model, proof),
      });
      card.before = model.before.slice();
      card.scope = 'root';
      card.role = 'derive';
      card.recordIndices = model.recordIndices.slice();
      assertRequiredCard(card, model, proof);
      for (const group of model.colorGroups)
        for (const cell of group.cells)
          colors.set(cell, group.color);
      cards.push(card);
      items.push({
        entry: model.entries[0],
        entries: model.entries,
        analysis: model,
        card, writer,
      });
    }
    if (!sameCells(cards.flatMap(card => card.recordIndices),
        replay.entries.map((_, index) => index)) ||
        !sameCells(cards.flatMap(card => card.recordIndices), analysis.recordIndices))
      fail('多卡必经链没有按原时序覆盖全部根步骤，每步恰一次');
    const html = writer.html(proof, cards, options.assumedCells || []);
    for (const color of new Set(colors.values()))
      if (!html.includes('wr-' + color))
        fail(`HTML 棋盘缺少 ${color} 区域染色`);
    return {
      writer, cards, analysis, items,
      recordIndices: analysis.recordIndices.slice(),
      html, text: writer.text(cards), colors,
    };
  }

  function renderChain(proof, suppliedTrace, options = {}) {
    if (!looksLikeChain(proof)) return null;
    const replay = verifyCompleteProof(proof, suppliedTrace);
    if (replay.shape.kind === 'required-path')
      return renderRequiredPath(replay, options);
    const model = inspectChain(replay);
    const writer = options.writer || View.createProofWriter(replay.proof);
    const number = Number.isInteger(options.number) ? options.number : 1;
    const colors = modelColors(model);
    const reserved = model.colorGroups.map(group => ({
      cells: group.cells.slice(),
      color: group.color,
    }));
    const card = writer.card({
      number,
      before: model.before.slice(),
      conclusions: model.finish.conclusions.map(item => ({ ...item })),
      reserved,
      css: 'punified-card px-snake-separator-chain',
      describe: api => chainCardContent(api, model),
    });
    card.before = model.before.slice();
    card.scope = 'root';
    card.role = 'derive';
    card.recordIndices = model.recordIndices.slice();
    assertChainCard(card, model);
    const html = writer.html(replay.proof, [card], options.assumedCells || []);
    for (const color of new Set(colors.values()))
      if (!html.includes('wr-' + color))
        fail(`HTML 棋盘缺少 ${color} 区域染色`);
    return {
      writer, cards: [card], analysis: model,
      items: [{
        entry: replay.entries[0], entries: replay.entries,
        analysis: model, card, writer,
      }],
      recordIndices: model.recordIndices.slice(),
      html,
      text: writer.text([card]),
      colors,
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

  return Object.freeze({
    OP, renderChain, render, html, text,
  });
});
