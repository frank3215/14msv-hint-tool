/*
 * Reader-facing cards for a complete, replayed [M] uniform-group chain.
 *
 * Every public entry point replays the proof with Certificate.verifyProof and
 * requires the supplied trace to equal that complete replay. The view explains
 * only the directly countable family:
 *
 *   - one clue squeezes a uniform group by comparing the adjacent counts;
 *   - a count-twice group has a directly visible upper bound;
 *   - a later clue consumes one already published count fact;
 *   - optional count.remainder removes a published subgroup;
 *   - optional partition-tight reaches the upper counts of disjoint parts;
 *   - the last clue fixes a whole light group, followed by count-fill.
 *
 * Wider bounds produced by the mathematical module are deliberately rejected
 * here instead of being presented as readable prose.
 */
(function (root, factory) {
  if (typeof module === 'object' && module.exports)
    module.exports = factory(require('./engine.js'), require('./proof_core.js'),
      require('./proof_view.js'), require('./proof_certificate.js'),
      require('./proof_weighted_group_bounds.js'),
      require('./proof_unique_intersection_chain_view.js'),
      require('./proof_composition.js'));
  else
    root.HintProofWeightedGroupBoundsView = factory(root.HintEngine,
      root.HintProofCore, root.HintProofView, root.HintProofCertificate,
      root.HintProofWeightedGroupBounds, root.HintProofUniqueIntersectionChainView,
      root.HintProofComposition);
})(typeof self !== 'undefined' ? self : this,
function (E, Core, View, Certificate, GroupBounds, UniqueIntersectionChainView, Composition) {
  'use strict';

  const OP = GroupBounds.OPERATOR;
  const { UNK, SAFE, MINE } = Core;
  const CN = Object.freeze(['零', '一', '两', '三', '四', '五', '六', '七', '八']);
  const REGION_COLORS = Object.freeze([
    'blue', 'orange', 'violet', 'mint', 'rose', 'gold', 'indigo', 'lime',
  ]);
  const FORBIDDEN_FLAGS = Object.freeze([
    'liar', 'wall', 'cancellation', 'cross', 'p', 'e', 'snake',
    'domino', 'quad', 'triple', 'conn', 'outside', 'balance',
  ]);
  const BANNED = /名额|容量|份雷|联立|反证|反设|假设|分类|枚举|矛盾|搜索|轻格|点数|坐标|undefined|NaN|\u0001|\u0002/u;
  const ARITHMETIC = /[=+×÷−≤≥]/u;
  const withoutWeightMark = value =>
    String(value).replace(/(^|[^0-9零一二三四五六七八九十])×2/gu, '$1');
  const NEW_WEIGHT_KINDS = new Set([
    'empty-heavy', 'light-source', 'light-upper',
    'saturated-empty', 'saturated-full', 'rest-short',
  ]);

  const fail = message => {
    throw new Error('M 均匀组图卡：' + message);
  };
  function claimsContainerGuard() {
    if (UniqueIntersectionChainView &&
        typeof UniqueIntersectionChainView.validateClaimsContainers === 'function')
      return UniqueIntersectionChainView;
    const globalRoot = typeof self !== 'undefined' ? self :
      (typeof globalThis !== 'undefined' ? globalThis : null);
    const candidate = globalRoot?.HintProofUniqueIntersectionChainView;
    return candidate &&
      typeof candidate.validateClaimsContainers === 'function'
      ? candidate : null;
  }
  function validateRawProof(proof) {
    const guard = claimsContainerGuard();
    if (!guard) fail('缺少共享 claims 容器校验器');
    try {
      guard.validateClaimsContainers(proof, { directChain: true });
    } catch (error) {
      const message = error?.message || String(error);
      if (message.includes('原 proof 的类型、原型、数组空洞或属性描述符'))
        fail('原 proof 的类型、原型、数组字段或属性描述符不符合完整证书');
      fail(message);
    }
  }
  function compositionGuard() {
    if (Composition && typeof Composition.uniqueIntersection === 'function')
      return Composition;
    const globalRoot = typeof self !== 'undefined' ? self :
      (typeof globalThis !== 'undefined' ? globalThis : null);
    const candidate = globalRoot?.HintProofComposition;
    return candidate && typeof candidate.uniqueIntersection === 'function'
      ? candidate : null;
  }
  const own = (value, key) => Object.prototype.hasOwnProperty.call(value, key);
  const plain = value => value !== null &&
    typeof value === 'object' && !Array.isArray(value) &&
    Object.getPrototypeOf(value) === Object.prototype;
  const exactKeys = (value, keys) => plain(value) &&
    Reflect.ownKeys(value).length === keys.length &&
    keys.every(key => own(value, key));
  const allowedKeys = (value, keys) => plain(value) &&
    Reflect.ownKeys(value).every(key => keys.includes(key));
  const clone = value => structuredClone(value);
  const sorted = cells => Array.from(cells).sort((a, b) => a - b);
  const uniqueSorted = cells => {
    const out = sorted(cells);
    return out.every((cell, index) => index === 0 || cell > out[index - 1])
      ? out : null;
  };
  const sameCells = (a, b) => Array.isArray(a) && Array.isArray(b) &&
    a.length === b.length && a.every((cell, index) => cell === b[index]);
  const empty = value => Array.isArray(value) && value.length === 0;
  const noChildren = value => value === undefined || empty(value);
  const vector = (value, n) => (Array.isArray(value) || ArrayBuffer.isView(value)) &&
    value.length === n && Array.from(value).every(item =>
      item === UNK || item === SAFE || item === MINE);
  const sameState = (a, b) => vector(a, Array.from(a || []).length) &&
    vector(b, Array.from(a || []).length) &&
    Array.from(a).every((value, index) => value === Array.from(b)[index]);

  // Compare prototypes, ordered own keys and complete data descriptors. Holes,
  // extra array properties, symbols, hidden/non-writable fields and exotic
  // objects therefore cannot pass by merely stringifying to the same JSON.
  function same(a, b) {
    if (Object.is(a, b)) return true;
    if (a === null || b === null || typeof a !== 'object' || typeof b !== 'object')
      return false;
    const arrayA = Array.isArray(a), arrayB = Array.isArray(b);
    if (arrayA !== arrayB ||
        Object.getPrototypeOf(a) !== Object.getPrototypeOf(b)) return false;
    if (!arrayA && (!plain(a) || !plain(b))) return false;
    if (arrayA && a.length !== b.length) return false;
    const ak = Reflect.ownKeys(a), bk = Reflect.ownKeys(b);
    if (ak.length !== bk.length) return false;
    for (let index = 0; index < ak.length; index++) {
      const key = ak[index];
      if (key !== bk[index]) return false;
      const da = Object.getOwnPropertyDescriptor(a, key);
      const db = Object.getOwnPropertyDescriptor(b, key);
      if (!da || !db || da.enumerable !== db.enumerable ||
          da.configurable !== db.configurable) return false;
      const dataA = own(da, 'value'), dataB = own(db, 'value');
      if (dataA !== dataB) return false;
      if (!dataA) {
        if (da.get !== db.get || da.set !== db.set) return false;
      } else if (da.writable !== db.writable || !same(da.value, db.value)) {
        return false;
      }
    }
    return true;
  }

  const ref = value => {
    if (!exactKeys(value, ['kind', 'scope', 'id']) ||
        !['prop', 'bound'].includes(value.kind) || value.scope !== 'root' ||
        !Number.isSafeInteger(value.id) || value.id < 1) return null;
    return { kind: value.kind, scope: 'root', id: value.id };
  };
  const refKey = value => {
    const normalized = ref(value);
    return normalized
      ? JSON.stringify([normalized.kind, normalized.scope, normalized.id])
      : null;
  };
  const weightAt = (N, cell) =>
    E.mineWeight(Math.floor(cell / N), cell % N, true);
  const word = value => CN[value] === undefined ? String(value) : CN[value];

  function normalizeReads(value) {
    if (!Array.isArray(value)) return null;
    const out = [];
    for (const item of value) {
      if (!exactKeys(item, ['cell', 'val']) ||
          !Number.isSafeInteger(item.cell) ||
          ![UNK, SAFE, MINE].includes(item.val)) return null;
      out.push({ cell: item.cell, val: item.val });
    }
    out.sort((a, b) => a.cell - b.cell || a.val - b.val);
    if (new Set(out.map(item => item.cell)).size !== out.length) return null;
    return out;
  }

  function countBody(prop) {
    if (!exactKeys(prop, ['theory', 'body']) || prop.theory !== 'count' ||
        !plain(prop.body)) return null;
    const body = prop.body;
    if (!exactKeys(body, ['cells', 'side', 'value']) ||
        !Array.isArray(body.cells) || !body.cells.length ||
        !body.cells.every((cell, index) =>
          Number.isSafeInteger(cell) && cell >= 0 &&
          (index === 0 || body.cells[index - 1] < cell)) ||
        !['min', 'max', 'exact'].includes(body.side) ||
        !Number.isSafeInteger(body.value) || body.value < 0 ||
        body.value > body.cells.length) return null;
    return {
      cells: body.cells.slice(), side: body.side, value: body.value,
    };
  }

  function verifiedTrace(proof, supplied) {
    // Reuse the shared strict reader's raw canonical/claims guard before any
    // clone or Certificate replay, so metadata claims containers are rejected
    // without introducing another guard implementation.
    validateRawProof(proof);
    if (typeof Certificate?.verifyProof !== 'function')
      fail('公共 Certificate.verifyProof 不可用');
    let checked;
    try {
      checked = Certificate.verifyProof(clone(proof));
    } catch (error) {
      fail('公共重放异常：' + (error?.message || error));
    }
    if (!checked?.ok || !plain(checked.trace))
      fail('公共重放失败：' + (checked?.errors || []).join('；'));
    if (!same(supplied, checked.trace))
      fail('supplied trace 与公共重放的完整 trace 不一致');
    return checked.trace;
  }

  function proofContext(proof, trace) {
    if (!allowedKeys(proof, [
      'version', 'mode', 'N', 'rows', 'facts', 'clues', 'target', 'root',
      'multi', 'total', ...FORBIDDEN_FLAGS, 'coloring', 'reach',
      'stats', 'verified', 'verifyErrors',
    ]) || proof.version !== 2 || proof.mode !== 'direct' ||
        proof.multi !== true || proof.total != null ||
        FORBIDDEN_FLAGS.some(flag => proof[flag] !== undefined && proof[flag] !== false) ||
        !Core.validRows(proof.N, proof.rows) ||
        !Core.validTarget(proof.target, proof.N * proof.N) ||
        ![SAFE, MINE].includes(proof.target?.value))
      fail('只解释 [M] 根作用域的 v2 直接证明');
    const N = proof.N, n = N * N;
    const initial = Array.from(Core.parseRows(N, proof.rows));
    if (initial[proof.target.cell] !== UNK ||
        !vector(proof.facts, n) || !sameState(proof.facts, initial))
      fail('目标格或盘面已知事实无效');
    if (!Array.isArray(proof.clues) || !proof.clues.length)
      fail('缺少已授权线索');
    const seen = new Set(), clues = [];
    for (const clue of proof.clues) {
      if (!exactKeys(clue, ['cell', 'value']) ||
          !Number.isSafeInteger(clue.cell) || clue.cell < 0 ||
          clue.cell >= n || seen.has(clue.cell) ||
          !Number.isSafeInteger(clue.value)) fail('线索目录无效');
      const row = Math.floor(clue.cell / N), col = clue.cell % N;
      if (initial[clue.cell] !== SAFE ||
          E.clueValue(proof.rows[row][col], false) !== clue.value)
        fail('线索与盘面数字不一致');
      seen.add(clue.cell);
      clues.push({ cell: clue.cell, value: clue.value });
    }
    const root = proof.root;
    if (!exactKeys(root, ['scope', 'imports', 'assumptions', 'steps', 'finish', 'direct']) ||
        root.scope !== 'root' || root.direct !== true ||
        !empty(root.imports) || !empty(root.assumptions) ||
        !plain(root.finish) || root.finish.type !== 'goal' ||
        !Array.isArray(root.steps) || !root.steps.length)
      fail('根节点不是完整直接证明');
    if (!allowedKeys(trace, [
      'scope', 'version', 'before', 'imports', 'assumptions', 'assumed',
      'steps', 'finish', 'status', 'target', 'after', 'children',
    ]) || trace.scope !== 'root' || trace.version !== 2 ||
        trace.status !== 'proved' || !empty(trace.imports) ||
        !empty(trace.assumptions) || !noChildren(trace.children) ||
        !plain(trace.finish) || trace.finish.type !== 'goal' ||
        !same(trace.finish, root.finish) ||
        !same(trace.target, proof.target) ||
        !vector(trace.before, n) || !vector(trace.assumed, n) ||
        !vector(trace.after, n) || !sameState(trace.before, initial) ||
        !sameState(trace.assumed, initial) ||
        trace.after[proof.target.cell] !== proof.target.value ||
        !Array.isArray(trace.steps) ||
        trace.steps.length !== root.steps.length)
      fail('完整 trace 的起点、终点或结构不一致');
    const indices = trace.steps.map((_, index) => index);
    const goal = Certificate.directGoalSteps(trace, proof.target);
    const covered = Array.isArray(goal) ? goal.map(item => item?.index) : [];
    if (covered.length !== trace.steps.length ||
        new Set(covered).size !== trace.steps.length ||
        !covered.every(index => Number.isSafeInteger(index) &&
          index >= 0 && index < trace.steps.length))
      fail('完整链含有未进入目标证明的步骤');
    return {
      N, n, initial, clues, target: proof.target, root, trace, indices,
    };
  }

  function publishedFacts(published) {
    return Array.from(published.values()).map(record => ({
      kind: record.ref.kind, scope: 'root', id: record.ref.id,
      content: clone(record.ref.kind === 'bound' ? record.body : record.prop),
    }));
  }

  function resolvePremises(entry, step, published, bodyOnly = false) {
    if (!Array.isArray(step.premises) || !Array.isArray(entry.premises) ||
        !Array.isArray(entry.refs) ||
        step.premises.length !== entry.premises.length ||
        step.premises.length !== entry.refs.length)
      fail('前提数量不一致');
    return step.premises.map((raw, index) => {
      const normalized = ref(raw), declared = ref(entry.refs[index]);
      const item = entry.premises[index];
      if (!normalized || !declared || !same(normalized, declared) ||
          !plain(item) || !same(normalized, ref(item.ref)))
        fail('前提引用无效');
      const key = refKey(normalized), record = published.get(key);
      if (!record) fail('前提不是当前作用域已发布的结论');
      if (!same(item.fact, countBody(record.prop)))
        fail('前提内容与已发布事实不一致');
      if (bodyOnly) {
        if (own(item, 'prop')) fail('填格前提携带额外内容');
      } else {
        if (!exactKeys(item, ['ref', 'prop', 'fact']) ||
            !same(item.prop, record.prop))
          fail('前提命题与已发布事实不一致');
      }
      return {
        ref: normalized, prop: clone(record.prop), fact: clone(record.body),
        record,
      };
    });
  }

  function publishClaims(entry, step, published, records, index) {
    if (!Array.isArray(step.claims) || !step.claims.length ||
        !Array.isArray(entry.facts) || entry.facts.length !== step.claims.length)
      fail('发布结论数量不一致');
    const added = [];
    for (let j = 0; j < step.claims.length; j++) {
      const claim = step.claims[j], fact = entry.facts[j];
      if (!exactKeys(claim, ['id', 'prop']) ||
          !Number.isSafeInteger(claim.id) || claim.id < 1 ||
          !plain(claim.prop) || typeof claim.prop.theory !== 'string' ||
          !plain(claim.prop.body))
        fail('发布结论格式无效');
      const normalized = { kind: 'prop', scope: 'root', id: claim.id };
      const key = refKey(normalized);
      if (published.has(key)) fail('重复发布同一结论');
      if (!exactKeys(fact, ['kind', 'scope', 'id', 'content']) ||
          fact.kind !== 'prop' || fact.scope !== 'root' ||
          fact.id !== claim.id || !same(fact.content, claim.prop))
        fail('公开事实与结论不一致');
      const body = countBody(claim.prop), record = {
        ref: normalized, key, prop: clone(claim.prop), body,
        entry, index, claim, publishedIndex: records.length,
      };
      published.set(key, record);
      records.push(record);
      added.push(record);
    }
    return added;
  }

  function classifyGroupBounds(info, premises, step, context, entry) {
    const claims = step.claims.map(claim => countBody(claim.prop));
    if (claims.some(claim => !claim ||
        claim.cells.join(',') !== info.group.join(',')))
      fail('结论格组不是本步推出的同组格');
    const N = context.N;
    const weightOf = cells => cells.map(cell => weightAt(N, cell));
    const group = info.group, rest = info.rest;
    const around = Core.buildAdj(N)[info.clue.cell] || [];
    const knownFlags = around
      .filter(cell => entry.before[cell] === MINE)
      .map(cell => ({ cell, weight: weightAt(N, cell) }))
      .sort((a, b) => a.cell - b.cell);
    const knownScore = knownFlags.reduce((sum, flag) => sum + flag.weight, 0);
    if (knownScore !== info.knownScore)
      fail('已知旗计次与独立分析不一致');
    const base = {
      group, rest, weight: info.weight, residual: info.residual,
      knownFlags, clueReading: info.clue.value, knownScore,
      minGroup: info.minGroup, maxGroup: info.maxGroup,
      lowerRest: info.lowerRest, upperRest: info.upperRest,
    };
    const oldClaim = claims.length === 1 ? claims[0] : null;

    // A. Old no-premise squeeze/upper-heavy family, unchanged when it applies.
    if (!premises.length && info.knownScore === 0 && info.weight === 2 &&
        weightOf(rest).every(weight => weight === 1)) {
      if (!oldClaim) fail('无前提步骤只接受一条结论');
      const claim = oldClaim;
      if (claim.side === 'max' && claim.value === info.maxGroup &&
          claim.value > 0 && claim.value < group.length &&
          2 * (claim.value + 1) > info.residual)
        return {
          ...base, kind: 'upper-heavy', count: claim.value,
        };
      if (claim.side !== 'exact' || info.minGroup !== info.maxGroup ||
          claim.value !== info.minGroup)
        fail('无前提步骤只接受相邻夹定或眼前读数直接给出的上界');
      const k = claim.value, length = group.length;
      const lowMax = 2 * (k - 1) + rest.length;
      const highMin = 2 * (k + 1);
      if (k > 0 && lowMax >= info.residual)
        fail('少一颗重雷时仍可能达到读数');
      if (k < length && highMin <= info.residual)
        fail('多一颗重雷时仍未超过读数');
      return {
        ...base, kind: 'squeeze', count: k, lowMax, highMin,
        fillable: k === 0 || k === length,
      };
    }

    // New 1: heavy group, remaining reading below 2, so the group is empty.
    if (!premises.length && info.weight === 2 && info.residual < 2) {
      if (claims.length !== 1) fail('重格组空结论只接受一条结论');
      const claim = claims[0];
      if (!['exact', 'max'].includes(claim.side) || claim.value !== 0 ||
          info.minGroup !== 0 || info.maxGroup !== 0)
        fail('重格组空结论必须由余下读数不足 2 直接给出');
      return {
        ...base, kind: 'empty-heavy', count: 0, claimSide: claim.side,
        fillable: true,
      };
    }

    // New 3: light subgroup, remaining reading 1, so at most one mine.
    if (!premises.length && info.weight === 1 && info.residual === 1 &&
        claims.length === 1 && claims[0].side === 'max' &&
        claims[0].value === 1) {
      if (info.maxGroup !== 1 || group.length <= 1)
        fail('余下读数 1 只接受计一次子组的至多一颗结论');
      return { ...base, kind: 'light-upper', count: 1 };
    }

    // New 2: after known flags, every remaining unknown cell counts once.
    if (info.weight === 1 &&
        weightOf([...group, ...rest]).every(weight => weight === 1)) {
      if (claims.length < 1 || claims.length > 2)
        fail('全计一次来源步骤只接受一至两条结论');
      const sides = new Set();
      for (const claim of claims) {
        if (sides.has(claim.side))
          fail('全计一次来源步骤不得重复同一侧结论');
        sides.add(claim.side);
        if (claim.side === 'exact') {
          if (info.minGroup !== info.maxGroup ||
              claim.value !== info.minGroup)
            fail('恰有结论与读数范围不一致');
        } else if (claim.side === 'min') {
          if (claim.value !== info.minGroup || claim.value <= 0)
            fail('至少结论与读数范围不一致');
        } else {
          if (claim.value !== info.maxGroup || claim.value >= group.length)
            fail('至多结论与读数范围不一致');
        }
      }
      if (claims.length === 2 && !(sides.has('min') && sides.has('max')))
        fail('两条来源结论只能分别写至少和至多');
      if (claims.length === 2) {
        const min = claims.find(claim => claim.side === 'min');
        const max = claims.find(claim => claim.side === 'max');
        if (min.value >= max.value) fail('来源结论上下界范围无效');
      }
      let fillable = false, count = null;
      if (claims.length === 1 && claims[0].side === 'exact' &&
          (claims[0].value === 0 || claims[0].value === group.length)) {
        fillable = true;
        count = claims[0].value;
      }
      return {
        ...base, kind: 'light-source',
        claimBodies: claims.map(claim => clone(claim)),
        fillable, count,
      };
    }

    // New 4: zero-premise exact extremes directly readable from the clue.
    if (!premises.length && claims.length === 1 && claims[0].side === 'exact') {
      const claim = claims[0];
      if (info.residual === 0 && info.minGroup === 0 && info.maxGroup === 0 &&
          claim.value === 0) {
        return {
          ...base, kind: 'saturated-empty', count: 0,
          claimSide: 'exact', fillable: true,
        };
      }
      if (claim.value === group.length &&
          info.minGroup === group.length && info.maxGroup === group.length &&
          info.residual === info.greatestRestScore + info.weight * group.length) {
        return {
          ...base, kind: 'saturated-full', count: group.length,
          claimSide: 'exact', fillable: true,
        };
      }
    }

    // New 5: no premises; even all rest cells as mines (using the actual
    // board weights) plus all but one group cell cannot reach the residual,
    // so every cell of the uniform group must be a mine.
    if (!premises.length && claims.length === 1 &&
        claims[0].side === 'exact' && claims[0].value === group.length &&
        info.minGroup === group.length && info.maxGroup === group.length &&
        info.greatestRestScore + info.weight * (group.length - 1) < info.residual) {
      const restHeavy = rest.filter(cell => weightAt(N, cell) === 2).length;
      const restLight = rest.length - restHeavy;
      if (restHeavy * 2 + restLight !== info.greatestRestScore)
        fail('其余格权重与独立分析不一致');
      const lowMax = info.greatestRestScore + info.weight * (group.length - 1);
      return {
        ...base, kind: 'rest-short', count: group.length,
        claimSide: 'exact', fillable: true,
        restMax: info.greatestRestScore, restHeavy, restLight, lowMax,
      };
    }

    if (premises.length !== 1) fail('简单图卡每步只消费一条当前计数事实');
    if (!oldClaim) fail('带前提的简单图卡只接受一条结论');
    if (info.knownScore !== 0) fail('简单图卡不接受线索旁已有旗的计次');
    const premise = premises[0], body = premise.fact;
    if (!body) fail('前提不是普通雷数事实');
    const claim = oldClaim;

    // B. One exact heavy-subgroup fact; uncovered light cells count at most
    // once each, so a heavy group needs at least one mine.
    if (info.weight === 2) {
      if (body.side !== 'exact' ||
          body.cells.some(cell => !rest.includes(cell)) ||
          weightOf(body.cells).some(weight => weight !== 2))
        fail('至少一颗的步骤只接受重格组中已经校验的恰有事实');
      const heavy = body.cells.slice();
      const heavySet = new Set(heavy);
      const light = rest.filter(cell => !heavySet.has(cell));
      if (light.some(cell => weightAt(N, cell) !== 1) ||
          claim.side !== 'min' || claim.value !== 1 ||
          info.minGroup !== 1 || info.maxGroup !== group.length)
        fail('至少一颗的步骤只接受其余轻格至多各计一次的情形');
      const maxRest = 2 * body.value + light.length;
      if (info.residual - maxRest < 1 || info.residual - maxRest > 2)
        fail('至少一颗的步骤必须只差一次计雷');
      return {
        ...base, kind: 'min-heavy', heavier: heavy, lighter: light,
        premiseCount: body.value, maxRest,
      };
    }

    // C. One light group is fixed after the rest is accounted for. The rest
    // must be covered by one already published fact on count-twice cells.
    if (info.weight !== 1 || !sameCells(rest, body.cells) ||
        weightOf(rest).some(weight => weight !== 2) ||
        claim.side !== 'exact' || info.minGroup !== info.maxGroup ||
        claim.value !== info.minGroup)
      fail('收束步骤只接受“整组已由一次计雷前提给定”的情形');
    if (body.side === 'exact') {
      const remaining = info.residual - 2 * body.value;
      if (remaining !== 0 && remaining !== group.length)
        fail('恰有前提只能把这一组全填雷或全填空');
      return {
        ...base, kind: 'finish-group', covered: rest, premiseSide: 'exact',
        premiseCount: body.value, count: remaining,
        mode: remaining === 0 ? 'empty' : 'fill',
      };
    }
    if (body.side === 'min' && info.residual === 2 * body.value &&
        claim.value === 0)
      return {
        ...base, kind: 'finish-group', covered: rest, premiseSide: 'min',
        premiseCount: body.value, count: 0, mode: 'empty',
      };
    fail('收束步骤的前提只能是恰有，或正好够读数的至少');
  }

  function checkEntryShape(entry, step, index, expected, n) {
    if (!plain(entry) || !plain(step) || entry.index !== index ||
        entry.scope !== 'root' || entry.version !== 2 ||
        !noChildren(entry.children) || !noChildren(step.children) ||
        !same(step, entry.step) || !sameState(entry.before, expected) ||
        !vector(entry.after, n))
      fail('步骤索引、起点或子证明不合法');
  }

  function readGroupStep(context, entry, step, index, expected, published, records) {
    if (!exactKeys(step, [
      'kind', 'op', 'premises', 'args', 'claims', 'children',
    ]) || step.kind !== 'operator' || step.op !== OP ||
        !empty(step.children) || !exactKeys(step.args, ['clue', 'group']) ||
        !Array.isArray(step.premises) || step.premises.length > 1 ||
        !Array.isArray(step.claims) || step.claims.length < 1 ||
        step.claims.length > 2 ||
        entry.provider !== 'composition' || entry.variant !== OP ||
        entry.trust !== 'atomic')
      fail('weighted.group-bounds 步骤形状不合法');
    const premises = resolvePremises(entry, step, published);
    const F = publishedFacts(published);
    const snapshot = {
      st: Array.from(entry.before), facts: F, scope: 'root', version: 2,
    };
    const ctx = {
      N: context.N, n: context.n, rows: context.rows,
      facts: context.initial.slice(), clues: context.clues.map(item => ({ ...item })),
      target: context.target, multi: true, adj: Core.buildAdj(context.N),
    };
    let checked;
    try {
      checked = GroupBounds.operators[OP].check(ctx, snapshot, {
        step, claims: step.claims, premises,
      });
    } catch (error) {
      fail('独立算子复核异常：' + (error?.message || error));
    }
    if (!checked) fail('独立算子复核拒绝该步骤');
    const declaredReads = normalizeReads(entry.reads);
    const actualReads = normalizeReads(checked.reads);
    if (!declaredReads || !actualReads || !same(declaredReads, actualReads))
      fail('公开读取格与本步实际读取格不一致');
    const info = GroupBounds.analyzeWithPremises(
      ctx, snapshot, step.args, premises);
    if (!info) fail('独立分析没有得到可用范围');
    const classification = classifyGroupBounds(
      info, premises, step, context, entry);
    if (!sameState(entry.after, entry.before))
      fail('计数步骤不能改变格子状态');
    const oldKinds = new Set([
      'squeeze', 'upper-heavy', 'min-heavy', 'finish-group',
    ]);
    if (oldKinds.has(classification.kind)) {
      const added = publishClaims(entry, step, published, records, index);
      if (added.length !== 1 || !added[0].body)
        fail('本 View 每步只解释一条普通计数结论');
      const record = added[0];
      Object.assign(record, classification, {
        op: OP, clue: step.args.clue, residual: info.residual,
        premiseRecords: premises.map(item => item.record),
        premiseFacts: premises.map(item => item.fact),
        claimKey: record.key, cardNumber: null,
      });
      return {
        record, usedClue: step.args.clue, reads: actualReads,
      };
    }
    const start = records.length;
    const added = publishClaims(entry, step, published, records, index);
    if (added.length !== step.claims.length)
      fail('来源步骤没有完整发布全部结论');
    const wrapper = {
      ...classification,
      op: OP,
      clue: step.args.clue,
      residual: info.residual,
      ref: added[0].ref,
      key: added[0].key,
      prop: added[0].prop,
      body: added[0].body,
      claimRecords: added,
      premiseRecords: premises.map(item => item.record),
      premiseFacts: premises.map(item => item.fact),
      claimKey: added[0].key,
      entry, index, step, cardNumber: null,
    };
    for (const claimRecord of added) {
      claimRecord.stepRecord = wrapper;
      claimRecord.kind = classification.kind;
      claimRecord.classification = classification;
    }
    records.length = start;
    records.push(wrapper);
    return {
      record: wrapper, usedClue: step.args.clue, reads: actualReads,
    };
  }

  function readRemainder(context, entry, step, index, expected, published, records) {
    if (!exactKeys(step, [
      'kind', 'op', 'premises', 'args', 'claims', 'children',
    ]) || step.kind !== 'operator' || step.op !== 'count.remainder' ||
        !exactKeys(step.args, []) ||
        !empty(step.children) || !Array.isArray(step.claims) ||
        step.claims.length !== 1 || !Array.isArray(step.premises) ||
        entry.provider !== 'composition' || entry.variant !== 'remainder' ||
        entry.trust !== 'atomic' || step.premises.length !== 2)
      fail('只接受一条两项相减的 count.remainder');
    const premises = resolvePremises(entry, step, published);
    const whole = premises[0].fact, part = premises[1].fact;
    const claim = countBody(step.claims[0].prop);
    if (!whole || !part || !claim || whole.side !== 'exact' ||
        part.side !== 'exact' || claim.side !== 'exact' ||
        !part.cells.every(cell => whole.cells.includes(cell)))
      fail('余组相减必须使用两条恰有事实');
    const partSet = new Set(part.cells);
    const rest = whole.cells.filter(cell => !partSet.has(cell));
    if (!rest.length || rest.length === whole.cells.length ||
        !sameCells(claim.cells, rest) ||
        claim.value !== whole.value - part.value)
      fail('余组结论不是整组减去已发布子组');
    const expectedReads = whole.cells.map(cell => ({
      cell, val: entry.before[cell],
    }));
    if (!same(normalizeReads(entry.reads), normalizeReads(expectedReads)) ||
        !sameState(entry.after, entry.before))
      fail('余组相减的读取或状态变化不一致');
    const added = publishClaims(entry, step, published, records, index);
    if (added.length !== 1) fail('余组相减只能发布一条结论');
    const record = added[0];
    Object.assign(record, {
      kind: 'remainder', whole, part, result: claim,
      premiseRecords: premises.map(item => item.record),
      claimKey: record.key, cardNumber: null,
    });
    return { record };
  }

  function readPartition(context, entry, step, index, published, records) {
    if (!exactKeys(step, ['kind', 'id', 'bound', 'rule']) ||
        step.kind !== 'bound' || !Number.isSafeInteger(step.id) || step.id < 1 ||
        !exactKeys(step.rule, ['type', 'from']) ||
        step.rule.type !== 'partition-tight' ||
        !Array.isArray(step.rule.from) || step.rule.from.length < 3 ||
        entry.provider !== 'count' || entry.variant !== 'partition-tight' ||
        entry.trust !== 'atomic')
      fail('只接受完整的不相交分组上界收紧');
    const premises = resolvePremises(entry, {
      premises: step.rule.from,
    }, published, true);
    if (entry.premises.some(item => !exactKeys(item, ['ref', 'fact'])))
      fail('分组前提含有额外字段');
    const [whole, ...caps] = premises.map(item => item.fact);
    const result = countBody({ theory: 'count', body: step.bound });
    const cells = caps.flatMap(body => body.cells).sort((a, b) => a - b);
    const targetCap = caps.find(body => sameCells(body.cells, result?.cells));
    if (!result || whole.side !== 'exact' || result.side !== 'exact' ||
        caps.some(body => !['exact', 'max'].includes(body.side)) ||
        !sameCells(cells, whole.cells) ||
        caps.reduce((sum, body) => sum + body.value, 0) !== whole.value ||
        targetCap?.side !== 'max' || targetCap.value !== result.value ||
        premises[0].record.kind !== 'squeeze' ||
        premises.slice(1).some(item =>
          !['squeeze', 'upper-heavy'].includes(item.record.kind)) ||
        new Set(premises.map(item => item.record)).size !== premises.length)
      fail('分组结论必须来自整组恰有及覆盖整组的不相交上界');
    const reads = whole.cells.map(cell => ({ cell, val: entry.before[cell] }));
    if (!same(normalizeReads(entry.reads), normalizeReads(reads)) ||
        !sameState(entry.after, entry.before))
      fail('分组步骤的读取或盘面状态不一致');
    const normalized = { kind: 'bound', scope: 'root', id: step.id };
    const key = refKey(normalized);
    if (published.has(key) || !Array.isArray(entry.facts) ||
        entry.facts.length !== 1 ||
        !exactKeys(entry.facts[0], ['kind', 'scope', 'id', 'content']) ||
        entry.facts[0].kind !== 'bound' || entry.facts[0].scope !== 'root' ||
        entry.facts[0].id !== step.id ||
        !same(entry.facts[0].content, step.bound))
      fail('分组步骤没有准确发布其完整结论');
    const record = {
      kind: 'partition', ref: normalized, key,
      prop: { theory: 'count', body: clone(result) }, body: clone(result),
      whole, caps, result, entry, index, cardNumber: null,
      premiseRecords: premises.map(item => item.record),
    };
    published.set(key, record);
    records.push(record);
    return { record };
  }

  function readFill(context, entry, step, index, expected, published, records,
    previous) {
    const fillable = previous && (previous.kind === 'finish-group' ||
      (['empty-heavy', 'light-source', 'squeeze',
        'saturated-empty', 'saturated-full', 'rest-short'].includes(previous.kind) &&
        previous.fillable === true &&
        (previous.count === 0 || previous.count === previous.group.length)));
    if (!fillable)
      fail('填格必须紧接在收束一组格之后');
    const cells = previous.group.slice(), val = previous.count === 0 ? SAFE : MINE;
    const expectedConclusions = cells.map(cell => ({ cell, val }));
    const expectedRef = previous.ref, expectedKey = refKey(expectedRef);
    let facts = [];
    let provider, variant;

    if (step.kind === 'derive') {
      if (!exactKeys(step, ['kind', 'rule', 'conclusions']) ||
          !exactKeys(step.rule, ['type', 'from']) ||
          step.rule.type !== 'count-fill' ||
          !same(ref(step.rule.from), expectedRef) ||
          !Array.isArray(step.conclusions) ||
          !same(step.conclusions, expectedConclusions) ||
          !empty(entry.facts))
        fail('count-fill 推导与上一步结论不一致');
      provider = 'count';
      variant = 'count-fill';
    } else {
      if (!exactKeys(step, [
        'kind', 'op', 'premises', 'args', 'claims', 'children',
      ]) || step.kind !== 'operator' || step.op !== 'count.fill' ||
          !exactKeys(step.args, []) || !empty(step.children) ||
          !Array.isArray(step.claims) || step.claims.length !== cells.length ||
          !Array.isArray(step.premises) || step.premises.length !== 1 ||
          !same(ref(step.premises[0]), expectedRef))
        fail('count.fill 算子与上一步结论不一致');
      const usedIds = new Set();
      for (let j = 0; j < step.claims.length; j++) {
        const claim = step.claims[j];
        if (!exactKeys(claim, ['id', 'prop']) ||
            !Number.isSafeInteger(claim.id) || claim.id < 1 ||
            usedIds.has(claim.id) ||
            !exactKeys(claim.prop, ['theory', 'body']) ||
            claim.prop.theory !== 'bool' ||
            !exactKeys(claim.prop.body, ['cell', 'val']) ||
            claim.prop.body.cell !== cells[j] || claim.prop.body.val !== val)
          fail('count.fill 结论不覆盖整组格');
        usedIds.add(claim.id);
        if (!exactKeys(entry.facts[j], [
          'kind', 'scope', 'id', 'content',
        ]) || entry.facts[j].kind !== 'prop' ||
            entry.facts[j].scope !== 'root' ||
            entry.facts[j].id !== claim.id ||
            !same(entry.facts[j].content, claim.prop))
          fail('count.fill 公开事实不一致');
      }
      facts = entry.facts.slice();
      provider = 'composition';
      variant = 'count-fill';
    }
    if (entry.provider !== provider || entry.variant !== variant ||
        entry.trust !== 'atomic' || !Array.isArray(entry.refs) ||
        entry.refs.length !== 1 || !same(ref(entry.refs[0]), expectedRef))
      fail('填格步骤的提供者或引用不合法');
    if (step.kind === 'derive') {
      if (!Array.isArray(entry.premises) || entry.premises.length !== 1 ||
          !exactKeys(entry.premises[0], ['ref', 'fact']) ||
          !same(ref(entry.premises[0].ref), expectedRef) ||
          !same(entry.premises[0].fact, previous.body))
        fail('填格前提不是紧邻的收束事实');
    } else {
      const premises = resolvePremises(entry, step, published);
      if (premises.length !== 1 || premises[0].record.key !== expectedKey ||
          !same(premises[0].fact, previous.body))
        fail('填格前提不是紧邻的收束事实');
    }
    const expectedReads = cells.map(cell => ({
      cell, val: entry.before[cell],
    }));
    if (!same(normalizeReads(entry.reads), normalizeReads(expectedReads)))
      fail('填格读取的未定格不一致');
    const conclusions = expectedConclusions.map(item => ({ ...item }));
    const after = Array.from(entry.before);
    for (const item of conclusions) {
      if (after[item.cell] !== UNK) fail('填格目标不是未定格');
      after[item.cell] = item.val;
    }
    if (!sameState(entry.after, after) ||
        after[context.target.cell] !== context.target.value ||
        !cells.includes(context.target.cell))
      fail('填格后的盘面没有推出目标格');

    const fill = {
      kind: 'fill', cells, val, conclusions, facts,
      entry, step, index, source: previous,
    };
    // Boolean facts are retained only for public replay accounting.
    for (const fact of facts) {
      const key = refKey({
        kind: 'prop', scope: 'root', id: fact.id,
      });
      if (published.has(key)) fail('填格重复发布事实');
      published.set(key, { ref: { kind: 'prop', scope: 'root', id: fact.id },
        key, prop: clone(fact.content), body: null, entry, index });
    }
    return { fill, after };
  }

  function readUniqueStep(context, entry, step, index, expected, published, records) {
    if (!exactKeys(step, [
      'kind', 'op', 'args', 'premises', 'claims', 'children',
    ]) || step.kind !== 'operator' || step.op !== 'bool.unique-intersection' ||
        !empty(step.children) || !exactKeys(step.args, ['val']) ||
        ![SAFE, MINE].includes(step.args.val) ||
        !Array.isArray(step.premises) || step.premises.length < 2 ||
        !Array.isArray(step.claims) || !step.claims.length)
      fail('唯一交集步骤形状不合法');
    if (entry.provider !== 'composition' ||
        entry.variant !== 'bool.unique-intersection' ||
        entry.trust !== 'atomic' || !same(entry.refs, step.premises))
      fail('唯一交集步骤的提供者或引用记录不合法');
    const premises = resolvePremises(entry, step, published);
    const declaredReads = normalizeReads(entry.reads);
    if (!declaredReads || declaredReads.length)
      fail('唯一交集步骤不应读取新的盘面格');
    const facts = premises.map(premise => {
      const body = premise.fact;
      if (!body) fail('唯一交集前提不是普通雷数事实');
      const knownMines = body.cells.filter(cell =>
        entry.before[cell] === MINE).length;
      const cells = body.cells.filter(cell =>
        entry.before[cell] === UNK);
      const value = body.value - knownMines;
      if (!cells.length || value < 0 || value > cells.length)
        fail('唯一交集前提不能形成当前未定格的计数');
      return { cells, side: body.side, value };
    });
    const composition = compositionGuard();
    if (!composition) fail('公共 Composition.uniqueIntersection 不可用');
    const derived = composition.uniqueIntersection(facts, step.args.val);
    if (!derived || !Array.isArray(derived.common) || !derived.common.length ||
        !Array.isArray(derived.items) || !derived.items.length)
      fail('独立重算的唯一交集为空或不成立');
    if (step.claims.length !== derived.items.length)
      fail('唯一交集步骤必须发布全部推导结论');
    if (!Array.isArray(entry.facts) || entry.facts.length !== step.claims.length)
      fail('唯一交集步骤公开事实数量不符');
    const claimRecords = [], conclusions = [], usedIds = new Set();
    for (let j = 0; j < step.claims.length; j++) {
      const claim = step.claims[j], item = derived.items[j];
      if (!exactKeys(claim, ['id', 'prop']) ||
          !Number.isSafeInteger(claim.id) || claim.id < 1 ||
          usedIds.has(claim.id) ||
          !exactKeys(claim.prop, ['theory', 'body']) ||
          claim.prop.theory !== 'bool' ||
          !exactKeys(claim.prop.body, ['cell', 'val']) ||
          !Number.isSafeInteger(claim.prop.body.cell) ||
          claim.prop.body.cell < 0 || claim.prop.body.cell >= context.n ||
          ![SAFE, MINE].includes(claim.prop.body.val) ||
          claim.prop.body.cell !== item.cell || claim.prop.body.val !== item.val)
        fail('唯一交集步骤的全部结论必须与独立推导一致');
      usedIds.add(claim.id);
      const fact = entry.facts[j];
      if (!exactKeys(fact, ['kind', 'scope', 'id', 'content']) ||
          fact.kind !== 'prop' || fact.scope !== 'root' ||
          fact.id !== claim.id || !same(fact.content, claim.prop))
        fail('唯一交集步骤公开事实与结论不一致');
      const ref = { kind: 'prop', scope: 'root', id: claim.id };
      const key = refKey(ref);
      if (published.has(key)) fail('唯一交集步骤重复发布事实');
      const claimRecord = {
        kind: 'unique-conclusion', ref, key, prop: clone(claim.prop),
        body: null, entry, index, claim, cardNumber: null,
      };
      published.set(key, claimRecord);
      claimRecords.push(claimRecord);
      conclusions.push({ cell: item.cell, val: item.val });
    }
    const expectedAfter = Array.from(entry.before);
    for (const item of conclusions) {
      if (expectedAfter[item.cell] !== UNK)
        fail('唯一交集结论不得改写已知格');
      expectedAfter[item.cell] = item.val;
    }
    if (!sameState(entry.after, expectedAfter))
      fail('唯一交集步骤后的盘面与结论不一致');
    if (!conclusions.some(item => item.cell === context.target.cell &&
        item.val === context.target.value))
      fail('唯一交集步骤没有推出目标格结论');
    const record = {
      kind: 'unique-intersection',
      val: step.args.val,
      whole: facts[0], parts: facts.slice(1), common: derived.common.slice(),
      conclusions, claims: step.claims,
      premiseRecords: premises.map(item => item.record),
      premiseFacts: premises.map(item => item.fact),
      entry, index, step, cardNumber: null, claimRecords,
    };
    records.push(record);
    return { record };
  }

  function validateChain(context, trace) {
    const published = new Map(), records = [], steps = [];
    const usedClues = new Set();
    let expected = context.initial.slice();
    let fill = null;
    let uniqueRecord = null;
    for (let index = 0; index < trace.steps.length; index++) {
      const entry = trace.steps[index], step = entry?.step;
      checkEntryShape(entry, step, index, expected, context.n);
      if (!same(step, context.root.steps[index]))
        fail('trace 步骤与根证明不一致');
      if (fill) fail('填格后还有多余步骤');
      if (uniqueRecord) fail('唯一交集后还有多余步骤');
      const isFill = step.kind === 'derive' && step.rule?.type === 'count-fill' ||
        step.kind === 'operator' && step.op === 'count.fill';
      if (isFill) {
        if (index !== trace.steps.length - 1)
          fail('填格必须是完整链的最后一步');
        const last = records.at(-1);
        const cleared = readFill(context, entry, step, index, expected,
          published, records, last);
        fill = cleared.fill;
        expected = cleared.after;
        continue;
      }
      if (step.kind === 'operator' && step.op === OP) {
        const parsed = readGroupStep(context, entry, step, index, expected,
          published, records);
        usedClues.add(parsed.usedClue);
        expected = entry.after.slice();
        steps.push(parsed.record);
        continue;
      }
      if (step.kind === 'operator' && step.op === 'count.remainder') {
        const parsed = readRemainder(context, entry, step, index, expected,
          published, records);
        expected = entry.after.slice();
        steps.push(parsed.record);
        continue;
      }
      if (step.kind === 'bound' && step.rule?.type === 'partition-tight') {
        const parsed = readPartition(context, entry, step, index, published, records);
        expected = entry.after.slice();
        steps.push(parsed.record);
        continue;
      }
      if (step.kind === 'operator' && step.op === 'bool.unique-intersection') {
        if (index !== trace.steps.length - 1)
          fail('唯一交集必须是完整链的最后一步');
        const parsed = readUniqueStep(context, entry, step, index, expected,
          published, records);
        uniqueRecord = parsed.record;
        expected = entry.after.slice();
        steps.push(parsed.record);
        continue;
      }
      fail('完整链含有本 View 不解释的步骤：' +
        String(step.op || step.rule?.type || step.kind));
    }
    if (uniqueRecord) {
      if (fill) fail('唯一交集链不得再填格');
      if (!sameState(expected, trace.after))
        fail('唯一交集链没有推出目标状态');
      if (usedClues.size !== context.clues.length ||
          context.clues.some(clue => !usedClues.has(clue.cell)))
        fail('线索目录含有未参与证明的额外来源');
      const before = steps.slice(0, -1);
      if (!before.length) fail('唯一交集链缺少已校验的计数事实');
      const allowedUniqueSources = new Set([
        'squeeze', 'upper-heavy', 'empty-heavy', 'light-source',
        'light-upper', 'min-heavy', 'remainder', 'partition',
        'saturated-empty', 'saturated-full', 'rest-short',
      ]);
      if (before.some(record => !allowedUniqueSources.has(record.kind)))
        fail('唯一交集链含有本 View 不解释的步骤');
      const consumed = new Set(uniqueRecord.premiseRecords.map(item =>
        refKey(item.ref)));
      for (const record of before) {
        const refs = record.claimRecords
          ? record.claimRecords.map(item => refKey(item.ref))
          : [refKey(record.ref)];
        if (!refs.some(key => consumed.has(key)))
          fail('完整链含有未被后续使用的额外计数结论');
      }
      return {
        records: steps, fill: null, unique: uniqueRecord,
        prefix: before, bridge: null, lastFinish: uniqueRecord,
        nonfill: steps, usedClues, published,
      };
    }
    if (!fill || !sameState(expected, trace.after))
      fail('完整链没有以目标填格收束');
    if (usedClues.size !== context.clues.length ||
        context.clues.some(clue => !usedClues.has(clue.cell)))
      fail('线索目录含有未参与证明的额外来源');

    const nonfill = steps.slice();
    const lastRecord = nonfill.at(-1);
    const oldFinish = lastRecord?.kind === 'finish-group';
    const newFinish = lastRecord &&
      lastRecord.kind !== 'finish-group' &&
      ['empty-heavy', 'light-source', 'squeeze',
        'saturated-empty', 'saturated-full', 'rest-short'].includes(lastRecord.kind) &&
      lastRecord.fillable === true &&
      (lastRecord.count === 0 || lastRecord.count === lastRecord.group.length);
    if (!oldFinish && !newFinish)
      fail('说明链缺少最后的整组收束');
    if (newFinish) {
      if (fill.source !== lastRecord)
        fail('填格没有紧接在来源结论之后');
      const prefix = nonfill.slice(0, -1);
      const allowed = new Set([
        'squeeze', 'upper-heavy', 'empty-heavy', 'light-source',
        'light-upper', 'min-heavy', 'remainder', 'partition',
        'saturated-empty', 'saturated-full', 'rest-short',
      ]);
      if (prefix.some(record => !allowed.has(record.kind)))
        fail('只支持可读来源结论与最后整组收束');
      const consumed = new Set([refKey(fill.source.ref)]);
      for (const record of steps)
        for (const premise of record.premiseRecords || [])
          consumed.add(refKey(premise.ref));
      for (const record of steps) {
        if (record === lastRecord) continue;
        const refs = record.claimRecords
          ? record.claimRecords.map(item => refKey(item.ref))
          : [refKey(record.ref)];
        if (!refs.some(key => consumed.has(key)))
          fail('完整链含有未被后续使用的额外计数结论');
      }
      return {
        records: steps, fill, prefix, bridge: null, lastFinish: lastRecord,
        nonfill, usedClues, published,
      };
    }
    let prefix = nonfill.slice(0, -1);
    let bridge = null;
    if (prefix.length && ['min-heavy', 'remainder', 'partition'].includes(prefix.at(-1).kind))
      bridge = prefix.pop();
    if (!prefix.length || prefix.some(record =>
      record.kind !== 'squeeze' &&
      !(bridge?.kind === 'partition' && record.kind === 'upper-heavy')))
      fail('只支持若干直接夹定及上界，接一次必要计数接力，再接整组收束');

    const lastFinish = nonfill.at(-1);
    const expectedPrev = bridge || prefix.at(-1);
    if (lastFinish.premiseRecords.length !== 1 ||
        lastFinish.premiseRecords[0] !== expectedPrev)
      fail('收束步骤没有直接消费紧邻的上一条计数结论');
    if (bridge?.kind === 'min-heavy') {
      if (bridge.premiseRecords.length !== 1 ||
          bridge.premiseRecords[0] !== prefix.at(-1))
        fail('至少一颗步骤没有直接消费紧邻的夹定结论');
    } else if (bridge?.kind === 'remainder') {
      if (prefix.length < 2 || bridge.premiseRecords.length !== 2 ||
          bridge.premiseRecords.some(record => record.kind !== 'squeeze') ||
          new Set(bridge.premiseRecords).size !== 2)
        fail('余组相减必须正好消费两条夹定结论');
    } else if (bridge?.kind === 'partition') {
      if (bridge.premiseRecords.length !== prefix.length ||
          prefix.some(record => !bridge.premiseRecords.includes(record)))
        fail('分组收紧必须消费前面的全部夹定和上界结论');
    }

    const consumed = new Set([refKey(fill.source.ref)]);
    for (const record of steps)
      for (const premise of record.premiseRecords || [])
        consumed.add(refKey(premise.ref));
    for (const record of steps) {
      if (record.kind === 'finish-group') continue;
      if (!consumed.has(refKey(record.ref)))
        fail('完整链含有未被后续使用的额外计数结论');
    }
    return {
      records: steps, fill, prefix, bridge, lastFinish,
      nonfill, usedClues, published,
    };
  }

  function validateInputBinding(proof, input) {
    if (!plain(input))
      fail('原始输入不是普通对象');
    if (input.N !== proof.N || !Array.isArray(input.rows) ||
        input.rows.length !== proof.rows.length ||
        input.rows.some((row, index) => row !== proof.rows[index]))
      fail('证明盘面与原始输入不一致');
    if (!plain(input.target) || input.target.cell !== proof.target.cell ||
        input.target.value !== proof.target.value)
      fail('证明目标与原始输入不一致');
    if (input.multi !== true)
      fail('原始输入没有启用 [M]');
    if (!Array.isArray(input.evidence))
      fail('原始输入缺少最小 evidence');
    const clues = new Map();
    for (const item of input.evidence) {
      if (!plain(item) || item.kind !== 'clue' ||
          !Number.isSafeInteger(item.cell) || !Number.isInteger(item.value) ||
          clues.has(item.cell))
        fail('原始输入 evidence 只接受不重复的线索');
      clues.set(item.cell, item.value);
    }
    if (proof.clues.length !== clues.size ||
        proof.clues.some(clue => clues.get(clue.cell) !== clue.value))
      fail('证明授权线索与原始输入最小 evidence 不一致');
    if (own(input, 'total') && input.total !== null && input.total !== undefined)
      fail('原始输入不得携带未使用总雷数');
    for (const flag of FORBIDDEN_FLAGS) {
      if (own(input, flag) && input[flag] !== undefined && input[flag] !== false)
        fail('原始输入启用了未使用规则：' + flag);
    }
  }

  function analyze(proof, supplied, options = {}) {
    const trace = verifiedTrace(proof, supplied);
    const context = proofContext(proof, trace);
    context.rows = proof.rows.slice();
    const chain = validateChain(context, trace);
    const hasUnique = chain.records.some(record =>
      record.kind === 'unique-intersection');
    if (options && own(options, 'input') && options.input !== undefined) {
      if (hasUnique) {
        try {
          UniqueIntersectionChainView.validateChain(
            proof, supplied, { input: options.input });
        } catch (error) {
          fail(error?.message || String(error));
        }
      }
      validateInputBinding(proof, options.input);
    }
    return { proof, trace, context, ...chain };
  }

  function inspect(proof, supplied, options = {}) {
    return analyze(proof, supplied, options);
  }

  function recordSets(record) {
    if (['squeeze', 'upper-heavy'].includes(record.kind))
      return [record.group, record.rest];
    if (record.kind === 'min-heavy')
      return [record.group, record.heavier, record.lighter];
    if (record.kind === 'finish-group') return [record.group, record.covered];
    if (record.kind === 'remainder')
      return [record.whole.cells, record.part.cells, record.result.cells];
    if (record.kind === 'partition')
      return [record.whole.cells, ...record.caps.map(body => body.cells)];
    if (record.kind === 'empty-heavy')
      return [record.group, record.rest];
    if (record.kind === 'light-upper')
      return [record.group, record.rest];
    if (record.kind === 'light-source')
      return [record.group, record.rest,
        ...(record.premiseFacts || []).map(fact => fact.cells)];
    if (record.kind === 'saturated-empty' ||
        record.kind === 'saturated-full' || record.kind === 'rest-short')
      return [record.group, record.rest];
    if (record.kind === 'unique-intersection')
      return [record.whole.cells, ...record.parts.map(part => part.cells),
        record.common];
    return [];
  }

  // Partition every multi-cell set used by the chain into cells with identical
  // membership. Each atom receives one stable color; any group is then named
  // as the union of its atoms. Repeated and overlapping groups therefore stay
  // traceable without pretending that containment is an identical set.
  function stableColoring(records) {
    const sets = [], seen = new Set();
    for (const record of records) {
      for (const values of recordSets(record)) {
        if (!Array.isArray(values) || values.length < 2) continue;
        const cells = uniqueSorted(values);
        if (!cells) continue;
        const key = cells.join(',');
        if (!seen.has(key)) {
          seen.add(key);
          sets.push(cells);
        }
      }
    }
    const setObjects = sets.map(cells => new Set(cells));
    const universe = sorted([...new Set(sets.flat())]);
    const grouped = new Map();
    for (const cell of universe) {
      const signature = setObjects.map(set => set.has(cell) ? '1' : '0').join('');
      if (!grouped.has(signature)) grouped.set(signature, []);
      grouped.get(signature).push(cell);
    }
    const atoms = [...grouped.values()]
      .map(cells => cells.slice().sort((a, b) => a - b))
      .sort((a, b) => a[0] - b[0]);
    const atomIndices = values => {
      const wanted = new Set(values), indices = new Set();
      for (let index = 0; index < atoms.length; index++) {
        if (atoms[index].every(cell => wanted.has(cell))) indices.add(index);
      }
      return indices;
    };
    const neighbours = atoms.map(() => new Set());
    for (const record of records) {
      const together = new Set();
      for (const values of recordSets(record)) {
        if (!Array.isArray(values) || values.length < 2) continue;
        for (const index of atomIndices(values)) {
          if (atoms[index].length > 1) together.add(index);
        }
      }
      for (const left of together) {
        for (const right of together) {
          if (left !== right) neighbours[left].add(right);
        }
      }
    }
    const globallyUsed = new Set(), colors = new Array(atoms.length).fill(null);
    for (let index = 0; index < atoms.length; index++) {
      if (atoms[index].length < 2) continue;
      const forbidden = new Set();
      for (const other of neighbours[index]) {
        if (colors[other]) forbidden.add(colors[other]);
      }
      const color = REGION_COLORS.find(item =>
        !globallyUsed.has(item) && !forbidden.has(item)) ||
        REGION_COLORS.find(item => !forbidden.has(item));
      if (!color) fail('同一图卡需要超过现有数量的独立色区');
      colors[index] = color;
      globallyUsed.add(color);
    }
    for (let index = 0; index < atoms.length; index++)
      if (colors[index] === null) colors[index] = REGION_COLORS[0];
    const coloredAtoms = atoms.map((cells, index) => ({
      cells, color: colors[index], index,
    }));
    const reserved = coloredAtoms
      .filter(atom => atom.cells.length > 1)
      .map(atom => ({ cells: atom.cells.slice(), color: atom.color }));
    const parts = values => {
      const wanted = new Set(values);
      const found = coloredAtoms.filter(atom =>
        atom.cells.every(cell => wanted.has(cell)));
      if (found.reduce((sum, atom) => sum + atom.cells.length, 0) !== wanted.size)
        fail('格组没有被原子分区完整覆盖');
      return found;
    };
    return { atoms: coloredAtoms, reserved, parts };
  }

  function groupName(api, cells, coloring) {
    if (cells.length === 1) return api.letter(cells[0]);
    const parts = coloring.parts(cells);
    return parts.map(atom => atom.cells.length === 1
      ? api.letter(atom.cells[0]) : api.group(atom.cells)).join('、');
  }

  function exactTitle(api, cells, count, coloring) {
    const name = groupName(api, cells, coloring);
    if (cells.length === 1) return count === 0 ? `${name}为空` : `${name}是雷`;
    if (count === 0) return `${name}全为空`;
    if (count === cells.length) return `${name}全是雷`;
    return `${name}恰有${word(count)}颗雷`;
  }

  function minTitle(api, cells, count, coloring) {
    const name = groupName(api, cells, coloring);
    return `${name}至少有${word(count)}颗雷`;
  }

  function squeezeContent(record, fill, context, coloring) {
    return api => {
      const g = groupName(api, record.group, coloring);
      const r = record.rest.length
        ? groupName(api, record.rest, coloring) : '';
      const clue = api.clue(record.clue);
      const title = exactTitle(api, record.group, record.count, coloring);
      const count = record.count, restLength = record.rest.length;
      if (fill) {
        const lines = [];
        const groupPhrase = record.group.length === 1
          ? `${g}是重格` : `${g}都是重格`;
        lines.push(
          `${groupPhrase}，${g}里的雷在${clue}中都计两次` +
            (restLength ? `；${r}里的雷都只计一次。` : '。'),
          `${clue}的读数是 ${record.residual}。`,
        );
        if (count === 0) {
          lines.push(
            `读数 ${record.residual} 不够 2 次，${g}里的雷每颗计两次，` +
              `所以${g}${record.group.length === 1 ? '为空' : '全为空'}。`,
          );
        } else {
          if (restLength) {
            const lightSize = restLength === 1
              ? `${r}只有一格，是雷时只计一次`
              : `${r}只有${word(restLength)}格，每格只计一次`;
            lines.push(
              `${lightSize}，全放雷也最多计到 ${restLength}，` +
                `仍不够读数 ${record.residual}；` +
                `读数 ${record.residual} 还要靠${g}的雷来补。`,
            );
          } else {
            lines.push(`读数 ${record.residual} 还要靠${g}的雷来达到。`);
          }
          if (record.group.length === 1) {
            lines.push(`${g}是重格，一颗雷计两次，所以${g}是雷。`);
          } else {
            lines.push(
              `${g}里少于${word(count)}颗重雷、只有${word(count - 1)}颗时，` +
                (restLength
                  ? `连同${r}全放雷最多也只计到 ${record.lowMax}，`
                  : `最多也只计到 ${record.lowMax}，`) +
                `仍达不到读数 ${record.residual}；` +
                `所以${g}的${word(count)}格全都是雷。`,
            );
            lines.push(`最后，${api.letter(context.target.cell)}是雷。`);
          }
        }
        return {
          title,
          text: lines,
          figureCaption:
            `${g}${record.group.length === 1 ? '是重格' : '都是重格'}；` +
              '右下角 ×2 标出重格。',
        };
      }
      const lightNoun = restLength === 1
        ? `${r}是雷时只计一次`
        : `${r}里的雷都只计一次`;
      const lines = [
        `${g}里的雷在${clue}中都计两次` +
          (restLength ? `，${lightNoun}。` : '。'),
        `${clue}的读数是 ${record.residual}。`,
      ];
      if (count > 0 && restLength) {
        const lightSize = restLength === 1
          ? `${r}只有一格，是雷时只计一次`
          : `${r}只有${word(restLength)}格，每格只计一次`;
        if (count === 1) {
          lines.push(
            `${lightSize}，最多数到 ${restLength}，` +
            `所以读数 ${record.residual} 里还须有${g}的雷。`,
          );
        } else {
          lines.push(
            `${lightSize}，最多数到 ${restLength}；` +
            `读数 ${record.residual} 余下的部分都须由${g}的雷提供。`,
          );
        }
      } else if (count > 0) {
        lines.push(`读数 ${record.residual} 还须靠${g}的雷来达到。`);
      }
      if (count > 1) {
        const withRest = restLength
          ? `${g}里${word(count - 1)}颗雷连同${r}最多只计到 ${record.lowMax}`
          : `${g}里${word(count - 1)}颗雷最多只计到 ${record.lowMax}`;
        lines.push(
          `${withRest}；读数 ${record.residual} 还要更多，` +
          `所以${g}里至少有${word(count)}颗雷。`,
        );
      }
      if (count < record.group.length) {
        lines.push(
          `${g}里的雷每颗计两次，` +
          `读数 ${record.residual} 最多只够${word(count)}颗。`,
        );
      }
      if (count === 0) lines.push('因此没有雷。');
      else if (count === record.group.length) lines.push(`因此${g}里全是雷。`);
      else lines.push(`因此恰有${word(count)}颗雷。`);
      return {
        title,
        text: lines,
        figureCaption:
          `${g}里的雷在线索中计两次` +
          (restLength
            ? `，${restLength === 1
              ? `${r}是雷时只计一次`
              : `${r}里的雷只计一次`}`
            : '') +
          '；单格用字母标出。',
      };
    };
  }

  function minHeavyContent(record, context, coloring) {
    return api => {
      const g = groupName(api, record.group, coloring);
      const h = groupName(api, record.heavier, coloring);
      const u = record.lighter.length
        ? groupName(api, record.lighter, coloring) : '';
      const clue = api.clue(record.clue);
      const title = minTitle(api, record.group, 1, coloring);
      const previous = record.premiseRecords[0].cardNumber;
      const lightNoun = record.lighter.length === 1
        ? `${u}是雷时只计一次`
        : `${u}里的雷只计一次`;
      const lines = [
        `${g}和${h}里的雷在${clue}中都计两次` +
          (record.lighter.length ? `，${lightNoun}。` : '。'),
        `${clue}的读数是 ${record.residual}。`,
        `第 ${previous} 张图卡已经推出${h}中恰有${word(record.premiseCount)}颗雷，` +
          `这些雷在${clue}中计 ${2 * record.premiseCount} 次。`,
      ];
      const missing = record.residual - record.maxRest;
      if (record.lighter.length === 1) {
        lines.push(
          `${u}只有一格，是雷时只计一次；${u}和${h}合起来` +
          `最多只计到 ${record.maxRest}，读数 ${record.residual} 还差 ${missing} 次。`,
        );
      } else if (record.lighter.length > 1) {
        lines.push(
          `${u}只有${word(record.lighter.length)}格，每格至多计一次；` +
          `${u}和${h}合起来最多只计到 ${record.maxRest}，` +
          `读数 ${record.residual} 还差 ${missing} 次。`,
        );
      } else {
        lines.push(
          `${h}已经数完线索的其余格，最多只计到 ${record.maxRest}，` +
          `读数 ${record.residual} 还差 ${missing} 次。`,
        );
      }
      lines.push(
        `还差的次数只能由${g}的雷补上；` +
        `${g}里的雷每颗计两次，因此${g}里至少有一颗雷。`,
      );
      return {
        title,
        text: lines,
        figureCaption:
          `${g}是待判断的格子，${h}是上一张图卡已经数过的格子；` +
          '这些格里的雷都计两次' +
          (record.lighter.length
            ? `，${record.lighter.length === 1
              ? `${u}是雷时只计一次`
              : `${u}里的雷只计一次`}`
            : '') +
          '。',
      };
    };
  }

  function recordNumber(record) {
    if (!record) return null;
    if (Number.isInteger(record.cardNumber)) return record.cardNumber;
    if (record.stepRecord && Number.isInteger(record.stepRecord.cardNumber))
      return record.stepRecord.cardNumber;
    return null;
  }

  function sourceSideText(side) {
    return side === 'exact' ? '恰有' : side === 'min' ? '至少有' : '至多有';
  }

  function knownFlagLines(api, record, clue) {
    if (!record.knownFlags || !record.knownFlags.length) return [];
    const clauses = record.knownFlags.map(flag =>
      `${api.cell(flag.cell)} 是${flag.weight === 2 ? '重格' : '普通格'}，` +
      `在${clue}中计${flag.weight === 2 ? '两' : '一'}次`);
    const flagNames = record.knownFlags
      .map(flag => `旗 ${api.cell(flag.cell)}`).join('、');
    return [
      `旗 ${clauses.join('，旗 ')}。`,
      `${clue}的读数是 ${record.clueReading}，扣去${flagNames} 计到的 ${record.knownScore} 次后，余下读数是 ${record.residual}。`,
    ];
  }

  function weightRuleLines() {
    return [
      '在 [M] 中，数字显示周围八格中雷的计次数：普通格的一颗雷计一次，重格的一颗雷计两次。',
      '重格在盘面上像棋盘格一样交替分布：左上角是普通格，横竖相邻的格一重一普通，斜对角的格同重。',
      '当前图中，每格右下角标着“×2”的角标表示重格，没有角标的是普通格。',
    ];
  }

  function claimRangeTitle(api, cells, claims, coloring) {
    const name = groupName(api, cells, coloring);
    if (claims.length === 1) {
      const claim = claims[0];
      if (claim.side === 'exact') return exactTitle(api, cells, claim.value, coloring);
      if (claim.side === 'min') return `${name}至少有${word(claim.value)}颗雷`;
      return `${name}至多有${word(claim.value)}颗雷`;
    }
    const min = claims.find(claim => claim.side === 'min');
    const max = claims.find(claim => claim.side === 'max');
    return `${name}至少有${word(min.value)}颗雷，至多有${word(max.value)}颗雷`;
  }

  function saturatedEmptyContent(record, fill, context, coloring) {
    return api => {
      const g = groupName(api, record.group, coloring);
      const r = record.rest.length
        ? groupName(api, record.rest, coloring) : '';
      const clue = api.clue(record.clue);
      const title = exactTitle(api, record.group, 0, coloring);
      const lines = knownFlagLines(api, record, clue);
      if (!record.knownFlags.length)
        lines.push(`${clue}的读数是 ${record.clueReading}。`);
      const restPart = r ? `还有${r}，它们和${g}` : `只有${g}`;
      const emptyPhrase = record.group.length === 1
        ? `${g}为空` : `${g}全为空`;
      if (record.knownFlags.length) {
        const lead = record.knownFlags.length === 1
          ? `旗 ${api.cell(record.knownFlags[0].cell)} 已经满足${clue}的读数`
          : `周围已有的${word(record.knownFlags.length)}面旗子已经满足${clue}的读数`;
        lines.push(
          `${lead}；剩下的未定格${restPart}` +
            `不管是普通格还是重格都不能再放雷，所以${emptyPhrase}。`,
        );
      } else {
        lines.push(
          `剩下的未定格${restPart}` +
            `不管是普通格还是重格都不能再放雷，所以${emptyPhrase}。`,
        );
      }
      if (fill && record.group.length > 1)
        lines.push(`最后，${api.letter(context.target.cell)}为空。`);
      return {
        title,
        text: lines,
        figureCaption:
          `${g}是待判断的格子；右下角 ×2 标出重格。`,
      };
    };
  }

  function saturatedFullContent(record, fill, context, coloring) {
    return api => {
      const g = groupName(api, record.group, coloring);
      const r = record.rest.length
        ? groupName(api, record.rest, coloring) : '';
      const clue = api.clue(record.clue);
      const title = exactTitle(api, record.group, record.count, coloring);
      const lines = knownFlagLines(api, record, clue);
      if (!record.knownFlags.length)
        lines.push(`${clue}的读数是 ${record.residual}。`);
      const allName = r ? `${r}和${g}` : g;
      const reading = record.knownFlags.length ? '余下读数' : '读数';
      lines.push(
        `周围未定格里，普通格每颗只计一次，重格每颗计两次；` +
          `周围全部未定格就是${allName}，只有它们全是雷，` +
          `才正好达到${reading} ${record.residual}。`,
      );
      if (record.group.length === 1) {
        lines.push(`所以${g}是雷。`);
      } else {
        lines.push(`所以${g}全是雷。`);
        if (fill)
          lines.push(`最后，${api.letter(context.target.cell)}是雷。`);
      }
      return {
        title,
        text: lines,
        figureCaption:
          `${g}是待判断的格子；右下角 ×2 标出重格。`,
      };
    };
  }

  function emptyHeavyContent(record, fill, context, coloring) {
    return api => {
      const g = groupName(api, record.group, coloring);
      const clue = api.clue(record.clue);
      const title = exactTitle(api, record.group, 0, coloring);
      const lines = knownFlagLines(api, record, clue);
      if (!record.knownFlags.length)
        lines.push(`${clue}的读数是 ${record.residual}。`);
      const heavy = record.group.length === 1 ? '是重格' : '都是重格';
      lines.push(
        `${g} ${heavy}，也就是每颗雷计两次的格子；` +
        `读数只剩 ${record.residual}，所以 ${g} 为空。`,
      );
      if (fill && !(record.group.length === 1 &&
          record.group[0] === context.target.cell))
        lines.push(`最后，${api.letter(context.target.cell)}${fill.val === MINE ? '是雷' : '为空'}。`);
      return {
        title,
        text: lines,
        figureCaption:
          `${g} ${heavy}；右下角 ×2 表示计两次。`,
      };
    };
  }

  function restShortContent(record, fill, context, coloring) {
    return api => {
      const g = groupName(api, record.group, coloring);
      const r = record.rest.length
        ? groupName(api, record.rest, coloring) : '';
      const clue = api.clue(record.clue);
      const title = exactTitle(api, record.group, record.count, coloring);
      const lines = knownFlagLines(api, record, clue);
      if (!record.knownFlags.length)
        lines.push(`${clue}的读数是 ${record.clueReading}。`);
      const reading = record.knownFlags.length ? '余下读数' : '读数';
      const groupSize = record.group.length;
      lines.push(
        `${g}${groupSize === 1
          ? '是重格'
          : `的${word(groupSize)}格都是带 ×2 的重格`}，` +
          `每颗雷在${clue}中计两次。`,
      );
      if (record.rest.length) {
        const restParts = [];
        if (record.restHeavy)
          restParts.push(`带 ×2 的重格${word(record.restHeavy)}格`);
        if (record.restLight)
          restParts.push(`没有角标的普通格${word(record.restLight)}格`);
        if (record.rest.length === 1) {
          lines.push(
            `其余未定格${r}是${record.restHeavy
              ? '带 ×2 的重格' : '没有角标的普通格'}，` +
              `就算它是雷也只计 ${record.restMax} 次。`,
          );
        } else {
          lines.push(
            `其余未定格${r}里有${restParts.join('、')}；` +
              `就算${r}全是雷，重格每颗计两次、普通格每颗计一次，` +
              `最多也只计到 ${record.restMax} 次。`,
          );
        }
        if (groupSize === 1) {
          lines.push(
            `只靠${r}仍不够${reading} ${record.residual}；` +
              `${g}是重格，一颗雷计两次，所以${g}是雷。`,
          );
        } else {
          lines.push(
            `${g}里少一颗重雷、只剩${word(groupSize - 1)}颗时，` +
              `连同${r}全放雷最多也只计到 ${record.lowMax} 次，` +
              `仍不够${reading} ${record.residual}；` +
              `所以${g}的${word(groupSize)}格全都是雷。`,
          );
          if (fill)
            lines.push(`最后，${api.letter(context.target.cell)}是雷。`);
        }
      } else {
        lines.push(
          `${g}里少一颗重雷、只剩${word(groupSize - 1)}颗时，` +
            `最多也只计到 ${record.lowMax} 次，` +
            `仍不够${reading} ${record.residual}；` +
            `所以${g}${groupSize === 1
              ? '是雷' : `的${word(groupSize)}格全都是雷`}。`,
        );
        if (fill && groupSize > 1)
          lines.push(`最后，${api.letter(context.target.cell)}是雷。`);
      }
      return {
        title,
        text: lines,
        figureCaption:
          `${g}${groupSize === 1 ? '是重格' : '都是重格'}；` +
            '右下角 ×2 标出重格。',
      };
    };
  }

  function lightUpperContent(record, context, coloring) {
    return api => {
      const g = groupName(api, record.group, coloring);
      const clue = api.clue(record.clue);
      const title = `${g}至多有${word(record.count)}颗雷`;
      const lines = knownFlagLines(api, record, clue);
      if (!record.knownFlags.length)
        lines.push(`${clue}的读数是 ${record.residual}。`);
      lines.push(
        `${g}是普通格，里面的雷在${clue}中都只计一次。`,
        `余下读数是 ${record.residual}；每颗雷只计一次，` +
          `读数 ${record.residual} 最多只够${g}里的一颗雷，` +
          `所以${g}至多有一颗雷。`,
      );
      return {
        title,
        text: lines,
        figureCaption:
          `${g}是普通格；右下角 ×2 标出重格。`,
      };
    };
  }

  function lightSourceContent(record, fill, context, coloring) {
    return api => {
      const g = groupName(api, record.group, coloring);
      const r = record.rest.length
        ? groupName(api, record.rest, coloring) : '';
      const clue = api.clue(record.clue);
      const claims = record.claimBodies;
      const title = claimRangeTitle(api, record.group, claims, coloring);
      const lines = knownFlagLines(api, record, clue);
      if (!record.knownFlags.length)
        lines.push(`${clue}的读数是 ${record.clueReading}。`);
      const identityCells = [...record.group, ...record.rest];
      const targetCell = context.target.cell;
      const identityParts = [];
      if (record.rest.length) identityParts.push(r);
      identityParts.push(g);
      const addTargetIdentity = !identityCells.includes(targetCell) &&
        weightAt(context.N, targetCell) === 1;
      if (addTargetIdentity) identityParts.push(api.letter(targetCell));
      const identityNames = identityParts.join('、');
      lines.push(
        `${identityNames}是普通格。`,
      );
      const flagLabel = record.knownFlags.length
        ? record.knownFlags.map(flag => `旗 ${api.cell(flag.cell)}`).join('、')
        : '';
      lines.push(record.knownFlags.length
        ? `扣去${flagLabel} 后，剩下未定的格每颗雷都只计一次。`
        : '剩下未定的格每颗雷都只计一次。');
      const premiseFacts = record.premiseFacts || [];
      const premiseRecords = record.premiseRecords || [];
      const premiseNames = premiseFacts.map(fact =>
        `${groupName(api, fact.cells, coloring)}` +
        `${sourceSideText(fact.side)}${word(fact.value)}颗雷`);
      for (let index = 0; index < premiseFacts.length; index++) {
        const fact = premiseFacts[index];
        const number = recordNumber(premiseRecords[index]);
        const name = groupName(api, fact.cells, coloring);
        lines.push(
          `第 ${number} 张图卡已推出${name}` +
          `${sourceSideText(fact.side)}${word(fact.value)}颗雷。`,
        );
      }
      const premiseCells = new Set(premiseFacts.flatMap(fact => fact.cells));
      const uncovered = record.rest.filter(cell => !premiseCells.has(cell));
      const uncoveredName = uncovered.length
        ? groupName(api, uncovered, coloring) : '';
      if (!record.rest.length) {
        lines.push(
          `其余未定格都在${g}里；余下读数 ${record.residual} 正好由这组里的雷提供。`,
        );
      } else if (!premiseFacts.length) {
        lines.push(
          `其余未定格还有${r}这 ${record.rest.length} 格，每颗雷也只计一次，` +
          `最多占去 ${record.rest.length} 次读数。`,
        );
      } else {
        const exactZero = claims.length === 1 &&
          claims[0].side === 'exact' && claims[0].value === 0;
        lines.push(exactZero
          ? `这条线索还看到${r}，里面每颗雷也只计一次。`
          : `这条线索还看到${r}，里面每颗雷也只计一次。` +
            `${premiseNames.join('、')}已经确定；` +
            (uncoveredName ? `${uncoveredName}即使有雷，每颗也只计一次。` : '') +
            `所以${r}合计最少计 ${record.lowerRest} 次、最多计 ${record.upperRest} 次。`);
      }
      if (claims.length === 1) {
        const claim = claims[0];
        if (claim.side === 'exact' && claim.value === 0 && premiseFacts.length) {
          if (premiseFacts.length === 1 && premiseFacts[0].side === 'exact') {
            const fact = premiseFacts[0];
            lines.push(
              `${groupName(api, fact.cells, coloring)}的${word(fact.value)}颗雷已经满足剩下的读数，` +
              `所以 ${g} 没有雷。`,
            );
          } else {
            lines.push(
              `${premiseNames.join('、')}已经确定；` +
              (uncoveredName ? `${uncoveredName} 仍是未定格；` : '') +
              `余下读数是 ${record.residual}，${g}里的雷每颗再计一次，所以${g}为空。`,
            );
          }
        } else {
          lines.push(claim.side === 'exact'
            ? claim.value === 0
              ? `所以${g}为空。`
              : claim.value === record.group.length
                ? `所以${g}全是雷。`
                : `所以${g}恰有${word(claim.value)}颗雷。`
            : claim.side === 'min'
              ? `所以${g}至少有${word(claim.value)}颗雷。`
              : `所以${g}至多有${word(claim.value)}颗雷。`);
        }
      } else {
        const min = claims.find(claim => claim.side === 'min');
        const max = claims.find(claim => claim.side === 'max');
        lines.push(
          `所以${g}至少有${word(min.value)}颗雷，` +
          `至多有${word(max.value)}颗雷。`,
        );
      }
      if (fill && !(record.group.length === 1 &&
          record.group[0] === context.target.cell))
        lines.push(`最后，${api.letter(context.target.cell)}${fill.val === MINE ? '是雷' : '为空'}。`);
      const flagCaption = record.knownFlags.map(flag =>
        `旗 ${api.cell(flag.cell)} 是${flag.weight === 2 ? '重格' : '普通格'}`).join('，');
      return {
        title,
        text: lines,
        figureCaption:
          (flagCaption ? `${flagCaption}；` : '') +
          `${identityNames}是普通格；右下角 ×2 标出重格。`,
      };
    };
  }

  function uniqueContent(record, context, coloring) {
    return api => {
      const whole = record.whole;
      const parts = record.parts;
      const wholeName = groupName(api, whole.cells, coloring);
      const partNames = parts.map(part => groupName(api, part.cells, coloring));
      const commonName = groupName(api, record.common, coloring);
      const title = record.conclusions.map(item =>
        `${api.letter(item.cell)}${item.val === MINE ? '是雷' : '为空'}`).join('，');
      const lines = [];
      const wholeNumber = recordNumber(record.premiseRecords[0]);
      const emptyCount = whole.cells.length - whole.value;
      const singleFact = (name, fact) => {
        if (fact.cells.length !== 1) return null;
        if (fact.value === 1 && fact.side !== 'max') return `${name}是雷`;
        if (fact.value === 0 && fact.side !== 'min') return `${name}为空`;
        return null;
      };
      const wholeSingle = whole.side === 'exact'
        ? singleFact(wholeName, whole) : null;
      lines.push(wholeSingle
        ? `第${wholeNumber}张卡已推出${wholeSingle}。`
        : `第 ${wholeNumber} 张图卡已推出整组${wholeName}共 ${whole.cells.length} 格` +
          `${sourceSideText(whole.side)}${word(whole.value)}颗雷，` +
          `所以只有${word(emptyCount)}格为空。`);
      for (let index = 0; index < parts.length; index++) {
        const part = parts[index];
        const number = recordNumber(record.premiseRecords[index + 1]);
        const partName = partNames[index];
        const partSingle = singleFact(partName, part);
        if (partSingle) {
          lines.push(`第${number}张卡已推出${partSingle}。`);
          continue;
        }
        lines.push(
          `第 ${number} 张图卡已推出其中${partName}共 ${part.cells.length} 格` +
          `${sourceSideText(part.side)}${word(part.value)}颗雷，` +
          (record.val === 0
            ? `因此${partName}里至少有一格为空。`
            : `因此${partName}里至少有一颗雷。`),
        );
      }
      const outsideCells = whole.cells.filter(cell =>
        !record.common.includes(cell));
      const outsideName = outsideCells.length
        ? groupName(api, outsideCells, coloring) : '';
      const conclusions = record.conclusions.map(item =>
        `${api.letter(item.cell)} ${item.val === MINE ? '是雷' : '为空'}`).join('、');
      if (record.val === 0) {
        lines.push(
          (record.common.length === 1
            ? `整组唯一的空格就在公共格${commonName}`
            : `整组唯一的空格在公共格${commonName}里`) +
          (outsideName ? `，${outsideName} 不能为空` : '') +
          `，因此 ${conclusions}。`,
        );
      } else {
        lines.push(
          (record.common.length === 1
            ? `整组唯一的雷就在公共格${commonName}`
            : `整组唯一的雷在公共格${commonName}里`) +
          (outsideName ? `，${outsideName} 不能为雷` : '') +
          `，因此 ${conclusions}。`,
        );
      }
      const allLight = whole.cells.every(cell =>
        weightAt(context.N, cell) === 1);
      return {
        title,
        text: lines,
        figureCaption:
          (allLight ? `${wholeName}是普通格；` : '') +
          '右下角 ×2 标出重格。',
      };
    };
  }

  function upperContent(record, coloring) {
    return api => {
      const g = groupName(api, record.group, coloring);
      const r = record.rest.length
        ? groupName(api, record.rest, coloring) : '';
      const clue = api.clue(record.clue);
      return {
        title: `${g}至多有${word(record.count)}颗雷`,
        text: [
          `${g}里的雷在${clue}中每颗计两次` +
            (r ? record.rest.length === 1
              ? `，${r}是雷时只计一次。` : `，${r}里的雷只计一次。` : '。'),
          `${clue}的读数是 ${record.residual}；` +
            `${g}里${word(record.count + 1)}颗雷就会计到 ${2 * (record.count + 1)}，` +
            `已经超过读数，所以${g}至多有${word(record.count)}颗雷。`,
        ],
        figureCaption: `${g}里的雷每颗计两次；其余格里的雷也会增加读数。`,
      };
    };
  }

  function partitionContent(record, preparation, coloring) {
    return api => {
      const g = groupName(api, record.result.cells, coloring);
      const whole = groupName(api, record.whole.cells, coloring);
      const title = exactTitle(api, record.result.cells, record.result.value, coloring);
      const lines = preparation ? upperContent(preparation, coloring)(api).text : [];
      lines.push(
        `第 ${record.premiseRecords[0].cardNumber} 张图卡已推出${whole}合计恰有` +
          `${word(record.whole.value)}颗雷。`,
      );
      for (let index = 0; index < record.caps.length; index++) {
        const body = record.caps[index], source = record.premiseRecords[index + 1];
        if (source === preparation) continue;
        const name = groupName(api, body.cells, coloring);
        lines.push(
          `第 ${source.cardNumber} 张图卡已推出其中${name}` +
            `${body.side === 'exact' ? '恰' : '至多'}有${word(body.value)}颗雷。`,
        );
      }
      const parts = record.caps.map(body => groupName(api, body.cells, coloring));
      const limits = record.caps.map((body, index) =>
        `${parts[index]}${body.side === 'exact' ? '恰有' : '至多有'}` +
          `${word(body.value)}颗雷`).join('、');
      lines.push(
        `${parts.join('、')}互不重叠，合起来是整组。${limits}；` +
          `各组最多能有的雷合起来，正好是整组已确定的${word(record.whole.value)}颗雷，` +
          `所以${g}必须有${word(record.result.value)}颗雷。`,
      );
      return {
        title, text: lines,
        figureCaption: `${parts.join('、')}互不重叠，合起来是整组。`,
      };
    };
  }

  function finishContent(record, fill, context, coloring) {
    return api => {
      const g = groupName(api, record.group, coloring);
      const h = groupName(api, record.covered, coloring);
      const clue = api.clue(record.clue);
      const target = api.letter(context.target.cell);
      const title = exactTitle(api, record.group, record.count, coloring);
      const previous = record.premiseRecords[0].cardNumber;
      const lines = [
        `${g}里的雷在${clue}中只计一次，${h}里的雷都计两次。`,
        `${clue}的读数是 ${record.residual}。`,
      ];
      if (record.premiseSide === 'min') {
        lines.push(
          `第 ${previous} 张图卡已经推出${h}中至少有${word(record.premiseCount)}颗雷；` +
          `这些雷每颗计两次，已经至少计到 ${2 * record.premiseCount}，` +
          `正好用完全部读数 ${record.residual}。`,
          `${h}已经用足${clue}的全部读数，${g}里每颗雷还会再计一次，` +
          `因此${g}里没有雷。`,
        );
      } else if (record.mode === 'fill') {
        lines.push(
          `第 ${previous} 张图卡已经推出${h}中恰有${word(record.premiseCount)}颗雷，` +
          `在${clue}中计 ${2 * record.premiseCount} 次。`,
          `线索还差 ${record.group.length} 次；${g}中每颗雷只计一次，` +
          `要补足这些，${g}的每一格都必须是雷。`,
        );
      } else {
        lines.push(
          `第 ${previous} 张图卡已经推出${h}中恰有${word(record.premiseCount)}颗雷，` +
          `在${clue}中计 ${2 * record.premiseCount} 次，` +
          `正好用完全部读数 ${record.residual}。`,
          `${h}已经用足${clue}的全部读数，${g}里每颗雷还会再计一次，` +
          `因此${g}里没有雷。`,
        );
      }
      lines.push(`最后，${target}${fill.val === MINE ? '是雷' : '为空'}。`);
      return {
        title,
        text: lines,
        figureCaption:
          `${g}是这一步定下的整组格，${h}是已经数过的格子；` +
          '格面直接显示推出的雷或空。',
      };
    };
  }

  function remainderContent(record, coloring) {
    return api => {
      const whole = groupName(api, record.whole.cells, coloring);
      const part = groupName(api, record.part.cells, coloring);
      const rest = groupName(api, record.result.cells, coloring);
      const wholeNumber = record.premiseRecords[0].cardNumber;
      const partNumber = record.premiseRecords[1].cardNumber;
      const title = exactTitle(
        api, record.result.cells, record.result.value, coloring);
      return {
        title,
        text: [
          `第 ${wholeNumber} 张图卡已推出${whole}合计恰有` +
            `${word(record.whole.value)}颗雷。`,
          `第 ${partNumber} 张图卡已推出其中${part}恰有` +
            `${word(record.part.value)}颗雷。`,
          `从图上看，${part}和${rest}正好合起来是整组；去掉${part}，` +
            `剩下的只有${rest}，所以${title}。`,
        ],
        figureCaption:
          `${whole}合在一起看；${part}是其中一部分，` +
          `${rest}是去掉${part}后剩下的部分。同一格只显示一种底色。`,
      };
    };
  }

  function cardGroups(chain) {
    const groups = [];
    for (let index = 0; index < chain.records.length; index++) {
      const record = chain.records[index];
      if (record.kind === 'finish-group') {
        groups.push({ record, fill: chain.fill });
        index++;
      } else if ((record.kind === 'empty-heavy' ||
          record.kind === 'light-source' ||
          record.kind === 'squeeze' ||
          record.kind === 'saturated-empty' ||
          record.kind === 'saturated-full' ||
          record.kind === 'rest-short') &&
          record.fillable === true && chain.fill &&
          chain.fill.source === record) {
        groups.push({ record, fill: chain.fill });
        index++;
      } else if (record.kind === 'upper-heavy' &&
          chain.records[index + 1]?.kind === 'partition' &&
          chain.records[index + 1].premiseRecords.includes(record)) {
        groups.push({ record: chain.records[index + 1], preparation: record });
        index++;
      } else {
        groups.push({ record });
      }
    }
    return groups;
  }

  function buildCards(analysis, options = {}) {
    const { proof, context, trace, records, fill } = analysis;
    const writer = options.writer || View.createProofWriter(proof);
    const groups = cardGroups(analysis);
    const coloring = stableColoring(records);
    const weightBadges = records.some(record =>
      NEW_WEIGHT_KINDS.has(record.kind) ||
      (record.kind === 'squeeze' && record.fillable === true));
    let number = Number.isInteger(options.number) ? options.number : 1;
    const cards = [];
    for (const group of groups) {
      const record = group.record;
      const firstCard = cards.length === 0;
      record.cardNumber = number;
      for (const claimRecord of record.claimRecords || [])
        claimRecord.cardNumber = number;
      if (group.preparation) group.preparation.cardNumber = number;
      const before = (group.preparation || record).entry.before.map(value => value);
      let content, conclusions = [], stepIndex = record.index;
      if (record.kind === 'finish-group') {
        conclusions = group.fill.conclusions.map(item => ({ ...item }));
        content = finishContent(record, group.fill, context, coloring);
        stepIndex = group.fill.index;
      } else if (record.kind === 'empty-heavy') {
        if (group.fill) {
          conclusions = group.fill.conclusions.map(item => ({ ...item }));
          stepIndex = group.fill.index;
        }
        content = emptyHeavyContent(record, group.fill, context, coloring);
      } else if (record.kind === 'light-source') {
        if (group.fill) {
          conclusions = group.fill.conclusions.map(item => ({ ...item }));
          stepIndex = group.fill.index;
        }
        content = lightSourceContent(record, group.fill, context, coloring);
      } else if (record.kind === 'saturated-empty') {
        if (group.fill) {
          conclusions = group.fill.conclusions.map(item => ({ ...item }));
          stepIndex = group.fill.index;
        }
        content = saturatedEmptyContent(record, group.fill, context, coloring);
      } else if (record.kind === 'saturated-full') {
        if (group.fill) {
          conclusions = group.fill.conclusions.map(item => ({ ...item }));
          stepIndex = group.fill.index;
        }
        content = saturatedFullContent(record, group.fill, context, coloring);
      } else if (record.kind === 'rest-short') {
        if (group.fill) {
          conclusions = group.fill.conclusions.map(item => ({ ...item }));
          stepIndex = group.fill.index;
        }
        content = restShortContent(record, group.fill, context, coloring);
      } else if (record.kind === 'light-upper') {
        content = lightUpperContent(record, context, coloring);
      } else if (record.kind === 'unique-intersection') {
        conclusions = record.conclusions.map(item => ({ ...item }));
        content = uniqueContent(record, context, coloring);
        stepIndex = record.index;
      } else if (record.kind === 'squeeze') {
        if (group.fill) {
          conclusions = group.fill.conclusions.map(item => ({ ...item }));
          stepIndex = group.fill.index;
        }
        content = squeezeContent(record, group.fill, context, coloring);
      } else if (record.kind === 'min-heavy') {
        content = minHeavyContent(record, context, coloring);
      } else if (record.kind === 'remainder') {
        content = remainderContent(record, coloring);
      } else if (record.kind === 'upper-heavy') {
        content = upperContent(record, coloring);
      } else if (record.kind === 'partition') {
        content = partitionContent(record, group.preparation, coloring);
      } else {
        fail('未知卡片类型');
      }
      const card = writer.card({
        number,
        before,
        conclusions,
        reserved: coloring.reserved,
        css: 'pweighted pweighted-group-bounds',
        weightBadges,
        weightLegend: weightBadges && firstCard,
        describe: api => {
          const description = content(api);
          let text = description.text;
          if (weightBadges && firstCard) {
            const intro = weightRuleLines();
            text = Array.isArray(text) ? intro.concat(text) : intro.concat([text]);
          }
          let figureCaption = description.figureCaption || '';
          if (weightBadges && !figureCaption.includes('×2')) {
            const note = '图中右下角 ×2 标出重格。';
            figureCaption = figureCaption ? figureCaption + note : note;
          }
          if (record.kind === 'remainder')
            return { ...description, text, figureCaption };
          if (record.kind === 'unique-intersection') {
            return {
              ...description,
              text: (Array.isArray(text) ? text : [text]).concat(
                `通用规律见${api.wiki('unique-intersection', '唯一空格或唯一雷必在共同格')}。`),
              figureCaption,
            };
          }
          return {
            ...description,
            text: (Array.isArray(text) ? text : [text]).concat(
              `计雷关系见${api.wiki('m-uniform-group-counts', '计一次与计两次的格组')}。`),
            figureCaption,
          };
        },
      });
      card.scope = 'root';
      card.role = record.kind === 'finish-group' || group.fill ||
        record.kind === 'unique-intersection' ? 'derive-end' : 'derive';
      card.recordIndices = record.kind === 'finish-group'
        ? [record.index, group.fill.index]
        : group.fill ? [record.index, group.fill.index]
          : group.preparation
            ? [group.preparation.index, record.index] : [record.index];
      cards.push(card);
      number++;
    }
    return { writer, cards };
  }

  function assertPlain(rendered) {
    if (!rendered?.cards?.length) fail('缺少可读证明卡');
    for (const card of rendered.cards) {
      const title = String(card.title || '').replace(/<[^>]*>/g, '');
      const text = String(card.text || '').replace(/<[^>]*>/g, '');
      if (/[?？]/u.test(title)) fail('结论标题不能写成问句');
      if (BANNED.test(title) || BANNED.test(text))
        fail('证明卡含抽象术语或未解析引用');
      if (ARITHMETIC.test(withoutWeightMark(title)) ||
          ARITHMETIC.test(withoutWeightMark(text)))
        fail('证明卡不能写成算式');
      if (/[=+×÷−≤≥]/u.test(String(card.after)))
        fail('卡片状态无效');
      if (card.opts?.targetCell !== undefined &&
          card.references?.singles?.includes(card.opts.targetCell) &&
          card.opts.letters?.get(card.opts.targetCell) !== 'A')
        fail('目标格必须显示为 A');
      for (const cells of card.references?.groups || []) {
        if (cells.length > 1 &&
            !cells.every(cell => card.opts?.regionColors?.has(cell)))
          fail('多格结论或比较组必须整组染色');
      }
      for (const clue of card.references?.clues || []) {
        if (!card.opts?.clueBadges?.has(clue))
          fail('引用线索必须显示序号');
      }
    }
  }

  function render(proof, supplied, options = {}) {
    const analysis = analyze(proof, supplied, options);
    const built = buildCards(analysis, options);
    const cards = built.cards;
    const rendered = {
      writer: built.writer,
      cards,
      html: built.writer.html(proof, cards),
      text: built.writer.text(cards),
      chain: analysis.records.map(record =>
        record.kind === 'finish-group' ||
          (analysis.fill && analysis.fill.source === record)
          ? `${record.kind}+fill` : record.kind),
    };
    assertPlain(rendered);
    return rendered;
  }

  return Object.freeze({
    handles: op => op === OP,
    inspect,
    render,
    assertPlain,
  });
});
