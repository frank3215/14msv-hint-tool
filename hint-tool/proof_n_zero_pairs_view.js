/*
 * Reader cards for a complete, replayed [N] zero-clue pair cancellation.
 *
 * Only checked proof steps whose complete public trace is supplied are
 * rendered.  v2 accepts the narrow color-balance -> group-parity ->
 * group-parity.tight -> count-fill chain.  v1 accepts one n-network-cancel
 * step.  In both cases the clue groups are rebuilt from the authorized clues
 * and the known board, never from rule.groups.
 *
 * Mathematical scope: every source clue must contribute a whole, nonempty
 * light group and a whole, nonempty dark group inside the target zero clue.
 * Those light/dark pairs must be pairwise disjoint.  After omitting all of
 * them, only cells of one checker color may remain.  v1 also requires every
 * involved zero clue to have equally many known flags on its two colors.
 * Arbitrary interlaced n-network-cancel certificates are rejected rather
 * than approximated by this view.
 *
 * Reader presentation: source cards list pairs in pages of two or three
 * (one only when the whole proof has one pair).  The final card again names
 * and marks every source pair, explains that they cover all unknown
 * neighbors of the target clue together with the remaining same-color
 * group, and fills that remainder empty.  Blue background always means the
 * light checker color and orange background always means the dark one.
 * Single-cell groups keep one letter; multi-cell groups use the same letter
 * on every cell and the same light/dark background across every card.  Thus
 * the figure, rather than a phrase such as "group B", carries the pairing.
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
    root.HintProofNZeroPairsView = factory(
      root.HintEngine,
      root.HintProofCore,
      root.HintProofView,
      root.HintProofCertificate
    );
})(typeof self !== 'undefined' ? self : this,
function (Engine, Core, View, Certificate) {
  'use strict';

  const { UNK, SAFE, MINE } = Core;
  const VARIANT = 'n-zero-pairs';
  const MAX_PAIRS_PER_PAGE = 3;
  const OTHER_RULES = [
    'conn', 'outside', 'quad', 'triple', 'multi', 'liar', 'wall',
    'cross', 'p', 'e', 'snake', 'balance', 'domino',
  ];
  const fail = message => { throw new Error('N 零线对子图卡：' + message); };

  const sorted = cells => [...new Set(cells)].sort((a, b) => a - b);
  const sameCells = (a, b) => Array.isArray(a) && Array.isArray(b) &&
    a.length === b.length && a.every((cell, index) => cell === b[index]);
  const sameState = (a, b) => Array.isArray(a) && Array.isArray(b) &&
    a.length === b.length && a.every((value, index) => value === b[index]);
  const valuesOf = value =>
    Array.isArray(value) || ArrayBuffer.isView(value) ? Array.from(value) : null;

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
  const sameObject = (a, b) => stable(a) === stable(b);

  const refKey = ref => {
    if (!ref || typeof ref !== 'object') return null;
    return stable({
      kind: ref.kind ?? 'prop',
      scope: ref.scope ?? null,
      id: ref.id ?? null,
    });
  };
  const propRef = (scope, id) => ({ kind: 'prop', scope, id });
  const validState = (state, n) => Array.isArray(state) && state.length === n &&
    state.every(value => value === UNK || value === SAFE || value === MINE);
  const isSubset = (small, large) => small.every(cell => large.includes(cell));
  const disjointAll = lists => {
    const seen = new Set();
    for (const cells of lists) for (const cell of cells) {
      if (seen.has(cell)) return false;
      seen.add(cell);
    }
    return true;
  };
  const minus = (base, removed) => base.filter(cell => !removed.includes(cell));

  function clueObject(clue) {
    return clue && typeof clue === 'object' && !Array.isArray(clue) &&
      Number.isInteger(clue.cell) && Number.isInteger(clue.value);
  }

  function proofFlags(proof) {
    if (!proof || (proof.version !== 1 && proof.version !== 2))
      fail('只支持 v1 或 v2 的 [N] 证明');
    if (proof.mode !== 'direct') fail('只接受直接证明');
    if (proof.cancellation !== true) fail('证明没有启用 [N]');
    if ((proof.coloring || 'checker') !== 'checker')
      fail('只接受 checker 棋盘色');
    if (proof.total !== null && proof.total !== undefined)
      fail('不接受总雷数 total');
    for (const key of OTHER_RULES)
      if (proof[key] === true) fail('证明混入了当前视图不支持的规则：' + key);
    if (!Number.isInteger(proof.N) || proof.N < 1 ||
        !Core.validRows(proof.N, proof.rows, false))
      fail('盘面行无效');
    const n = proof.N * proof.N;
    if (!Core.validTarget(proof.target, n))
      fail('目标格无效');
  }

  function boardContext(proof) {
    const N = proof.N, n = N * N;
    const initial = Array.from(Core.parseRows(N, proof.rows, false));
    if (initial[proof.target.cell] !== UNK || proof.target.value !== SAFE)
      fail('当前只渲染未知格推为空的目标');
    if (proof.facts !== undefined) {
      const declared = valuesOf(proof.facts);
      if (!declared || !validState(declared, n) || !sameState(declared, initial))
        fail('证明记录的 facts 与 rows 不一致');
    }
    if (!Array.isArray(proof.clues) || proof.clues.length < 2)
      fail('至少需要目标零线索和一条来源零线索');
    const clues = proof.clues.map(clue => {
      if (!clueObject(clue) || clue.value !== 0)
        fail('当前零线对子视图只接受读数为 0 的线索');
      return { cell: clue.cell, value: clue.value };
    });
    if (new Set(clues.map(clue => clue.cell)).size !== clues.length)
      fail('授权线索重复');
    const clueError = Core.clueEvidenceError(N, proof.rows, initial, clues,
      false, false, false, true, false);
    if (clueError) fail(clueError);
    for (const clue of clues) {
      const row = Math.floor(clue.cell / N), col = clue.cell % N;
      if (String(proof.rows[row])[col] !== '0')
        fail('授权线索不是盘面上的 0 线索');
    }
    return { N, n, initial, clues, adj: Core.buildAdj(N) };
  }

  function validateEnvelope(proof) {
    proofFlags(proof);
    const root = proof.root;
    if (!root || typeof root !== 'object' || Array.isArray(root) ||
        !Array.isArray(root.steps) || !root.steps.length)
      fail('缺少完整 root.steps');
    if (proof.version === 2) {
      if (root.scope !== 'root' || root.direct !== true ||
          !sameObject(root.imports || [], []) ||
          !sameObject(root.assumptions || [], []) ||
          !root.finish || root.finish.type !== 'goal' ||
          Object.keys(root.finish).length !== 1 ||
          Object.prototype.hasOwnProperty.call(root, 'assume') ||
          Object.prototype.hasOwnProperty.call(root, 'conflict') ||
          Object.prototype.hasOwnProperty.call(root, 'branches') ||
          Object.prototype.hasOwnProperty.call(root, 'cases'))
        fail('v2 根节点必须是无导入、无假设、无分支的 goal 直证');
    } else {
      if (root.direct !== true || root.assume !== null ||
          Object.prototype.hasOwnProperty.call(root, 'imports') ||
          Object.prototype.hasOwnProperty.call(root, 'assumptions') ||
          Object.prototype.hasOwnProperty.call(root, 'finish'))
        fail('v1 根节点必须是 assume:null 的无分支直证');
    }
    if (proof.imports && proof.imports.length) fail('证明含有 imports');
    if (Array.isArray(proof.root.steps) &&
        proof.root.steps.some(step => step?.children?.length))
      fail('证明步骤含有分支');
    for (const step of root.steps) {
      if (step?.children && step.children.length) fail('证明步骤含有分支');
    }
    if (Object.prototype.hasOwnProperty.call(proof, 'branches') &&
        proof.branches !== 0 && proof.branches !== false)
      fail('证明含有 branches');
  }

  function checkTrace(proof, suppliedTrace) {
    if (!suppliedTrace || typeof suppliedTrace !== 'object' ||
        Array.isArray(suppliedTrace) || !Array.isArray(suppliedTrace.steps))
      fail('必须提供完整成功 trace，而不是步骤片段');
    const checked = Certificate.verifyProof(structuredClone(proof));
    if (!checked.ok) fail('公共 Certificate.verifyProof 失败：' + checked.errors.join('；'));
    const trace = checked.trace;
    if (stable(suppliedTrace) !== stable(trace))
      fail('提供的完整 trace 与公共回放结果不一致');
    if (trace.status !== 'proved') fail('trace 不是成功终止');
    if (trace.scope !== 'root' || trace.version !== proof.version)
      fail('trace 的 scope 或 version 不符');
    if ((trace.imports || []).length || (trace.assumptions || []).length ||
        (trace.children || []).length)
      fail('trace 含导入、假设或分支');
    if (!Array.isArray(trace.steps) ||
        trace.steps.length !== proof.root.steps.length)
      fail('trace 步骤数与 root.steps 不一致');
    for (let i = 0; i < proof.root.steps.length; i++) {
      const entry = trace.steps[i];
      if (!entry || !entry.step) fail('trace 步骤残缺');
      if (entry.children && entry.children.length)
        fail('trace 步骤含分支');
      if (stable(proof.root.steps[i]) !== stable(entry.step))
        fail('root.steps 与 trace.steps 第 ' + (i + 1) + ' 项不匹配');
      if (entry.index !== undefined && entry.index !== i)
        fail('trace.index 顺序无效');
      if ((entry.step.premises || []).some(ref => ref?.kind === 'total') ||
          (entry.step.rule?.from && !Array.isArray(entry.step.rule.from) &&
            entry.step.rule.from.kind === 'total') ||
          (Array.isArray(entry.step.rule?.from) &&
            entry.step.rule.from.some(ref => ref?.kind === 'total')))
        fail('trace 读取了被禁止的总雷数 total');
      if (entry.step.children && entry.step.children.length)
        fail('trace 步骤含分支');
    }
    const ancestors = Certificate.directGoalSteps(trace, proof.target);
    const used = ancestors.map(entry => entry.index).sort((a, b) => a - b);
    if (ancestors.length !== trace.steps.length ||
        used.some((index, i) => index !== i))
      fail('完整 trace 含有未用于目标结论的额外步骤');
    if (!sameState(trace.before, Array.from(Core.parseRows(proof.N, proof.rows, false))))
      fail('trace.before 与盘面初始事实不一致');
    for (let i = 0; i < trace.steps.length; i++) {
      const entry = trace.steps[i];
      const before = valuesOf(entry.before), after = valuesOf(entry.after);
      if (!before || !after || !validState(before, proof.N * proof.N) ||
          !validState(after, proof.N * proof.N))
        fail('trace 状态无效');
      if (i === 0 && !sameState(before, trace.before))
        fail('第一步 before 与 trace.before 不一致');
      if (i > 0 && !sameState(before, valuesOf(trace.steps[i - 1].after)))
        fail('trace 相邻步骤 before/after 不连续');
    }
    if (!sameState(trace.after, valuesOf(trace.steps.at(-1).after)))
      fail('trace.after 与最后一步不一致');
    return { checked, trace, entries: trace.steps };
  }

  function relationForClue(N, initial, adj, clue) {
    const light = [], dark = [];
    const lightFlagCells = [], darkFlagCells = [];
    for (const cell of adj[clue.cell]) {
      const sign = Engine.cancellationSign(N, cell, 'checker');
      if (initial[cell] === UNK) (sign > 0 ? light : dark).push(cell);
      else if (initial[cell] === MINE)
        (sign > 0 ? lightFlagCells : darkFlagCells).push(cell);
    }
    light.sort((a, b) => a - b);
    dark.sort((a, b) => a - b);
    lightFlagCells.sort((a, b) => a - b);
    darkFlagCells.sort((a, b) => a - b);
    return {
      clue,
      light,
      dark,
      lightFlagCells,
      darkFlagCells,
      lightFlags: lightFlagCells.length,
      darkFlags: darkFlagCells.length,
      fixed: lightFlagCells.length - darkFlagCells.length,
      difference: darkFlagCells.length - lightFlagCells.length,
    };
  }

  function recomputeGroups(N, initial, adj, order) {
    const masks = new Map();
    for (let index = 0; index < order.length; index++) {
      for (const cell of adj[order[index].cell]) {
        if (initial[cell] !== UNK) continue;
        masks.set(cell, (masks.get(cell) || 0) | (1 << index));
      }
    }
    const fixed = order.map(clue => {
      let value = 0;
      for (const cell of adj[clue.cell])
        if (initial[cell] === MINE)
          value += Engine.cancellationSign(N, cell, 'checker');
      return value;
    });
    const map = new Map();
    for (const [cell, mask] of masks) {
      const sign = Engine.cancellationSign(N, cell, 'checker') > 0 ? 1 : -1;
      const key = mask + ':' + sign;
      if (!map.has(key)) map.set(key, { mask, sign, cells: [] });
      map.get(key).cells.push(cell);
    }
    const groups = [...map.values()]
      .map(group => ({ ...group, cells: sorted(group.cells) }))
      .sort((a, b) => a.mask - b.mask || b.sign - a.sign);
    return { groups, fixed };
  }

  function sameNetworkGroups(declared, actual) {
    if (!Array.isArray(declared) || declared.length !== actual.length) return false;
    return declared.every((group, index) => {
      const other = actual[index];
      return group && group.mask === other.mask && group.sign === other.sign &&
        sameCells(group.cells, other.cells);
    });
  }

  function conclusionsMatch(list, expected) {
    if (!Array.isArray(list)) return false;
    const normalized = list.map(item => ({ cell: item?.cell, val: item?.val }))
      .sort((a, b) => a.cell - b.cell);
    return sameObject(normalized, expected.map(cell => ({ cell, val: SAFE })));
  }

  /*
   * A v1 n-network-cancel certificate is readable here only when each other
   * zero clue supplies a whole light/dark pair inside the target clue and
   * all such pairs are pairwise disjoint.  This is the exact direct
   * cancellation described in the Wiki, not a claim about every network.
   */
  function analyzeV1(proof, base, envelope) {
    const { trace, entries } = envelope;
    if (entries.length !== 1 || proof.root.steps.length !== 1)
      fail('v1 视图只接受恰好一条 n-network-cancel');
    const entry = entries[0], step = entry.step, rule = step.rule;
    if (step.kind !== 'derive' || rule?.type !== 'n-network-cancel' ||
        !sameObject(Object.keys(rule).sort(), ['clues', 'fixed', 'groups', 'pins', 'type']))
      fail('v1 步骤不是完整的 n-network-cancel');
    if (!Array.isArray(rule.clues) || !rule.clues.length)
      fail('n-network-cancel 缺少来源线索');
    const ordered = rule.clues.map(clue => {
      if (!clueObject(clue) || clue.value !== 0) fail('网络线索必须为零线索');
      if (!base.clues.some(item => item.cell === clue.cell && item.value === clue.value))
        fail('网络引用了未授权线索');
      return { cell: clue.cell, value: clue.value };
    });
    if (new Set(ordered.map(clue => clue.cell)).size !== ordered.length)
      fail('网络线索重复');
    if (ordered.length !== base.clues.length ||
        base.clues.some(clue => !ordered.some(item => item.cell === clue.cell)))
      fail('网络没有恰好使用全部授权线索');
    if (ordered.length > 30) fail('网络来源线索超过可独立重算的掩码宽度');

    const recomputed = recomputeGroups(base.N, base.initial, base.adj, ordered);
    if (!sameNetworkGroups(rule.groups, recomputed.groups))
      fail('rule.groups 与从授权线索和盘面重算的组不一致');
    if (!Array.isArray(rule.fixed) || rule.fixed.length !== recomputed.fixed.length ||
        rule.fixed.some((value, index) => value !== recomputed.fixed[index]))
      fail('rule.fixed 与盘面已知雷重算不一致');
    if (recomputed.fixed.some(value => value !== 0))
      fail('零线索周围的已知旗在两色中不平衡');

    const relations = ordered.map(clue =>
      relationForClue(base.N, base.initial, base.adj, clue));
    if (!Array.isArray(step.conclusions))
      fail('n-network-cancel 缺少结论');
    const conclusionCells = step.conclusions.map(item => item.cell)
      .filter((cell, index, all) => all.indexOf(cell) === index);
    const conclusionSafe = conclusionsMatch(step.conclusions, conclusionCells);
    if (!conclusionSafe || !conclusionCells.length)
      fail('n-network-cancel 结论不是一组空格');

    if (!Array.isArray(rule.pins) || rule.pins.length !== 1)
      fail('当前视图只接受一个余下同色组的钉定');
    const pin = rule.pins[0];
    if (!pin || !Number.isInteger(pin.g) || pin.count !== 0 ||
        pin.g < 0 || pin.g >= recomputed.groups.length)
      fail('钉定不是容量下端点的空组');
    const pinned = recomputed.groups[pin.g];

    const candidates = [];
    for (let targetIndex = 0; targetIndex < relations.length; targetIndex++) {
      const targetRelation = relations[targetIndex];
      const sources = relations.filter((_, index) => index !== targetIndex);
      if (!sources.length) continue;
      const pairLists = [];
      let valid = true;
      for (const source of sources) {
        if (!source.light.length || !source.dark.length ||
            !isSubset(source.light, targetRelation.light) ||
            !isSubset(source.dark, targetRelation.dark)) {
          valid = false;
          break;
        }
        pairLists.push(source.light, source.dark);
      }
      if (!valid || !disjointAll(pairLists)) continue;
      const removedLight = pairLists.filter((_, index) => index % 2 === 0)
        .flat();
      const removedDark = pairLists.filter((_, index) => index % 2 === 1)
        .flat();
      const restLight = minus(targetRelation.light, removedLight);
      const restDark = minus(targetRelation.dark, removedDark);
      const onlyLight = restLight.length > 0 && restDark.length === 0;
      const onlyDark = restDark.length > 0 && restLight.length === 0;
      if (!onlyLight && !onlyDark) continue;
      const remaining = onlyLight ? restLight : restDark;
      if (!remaining.length ||
          !sameCells(remaining, sorted(remaining)) ||
          !remaining.includes(proof.target.cell) ||
          !sameCells(remaining, pinned.cells) ||
          !conclusionsMatch(step.conclusions, remaining))
        continue;
      if (pinned.sign !== (onlyLight ? 1 : -1)) continue;
      candidates.push({
        targetRelation,
        sources,
        remaining,
        remainingColor: onlyLight ? 'light' : 'dark',
        targetIndex,
        pinned,
      });
    }
    if (candidates.length !== 1)
      fail(candidates.length ?
        '网络中余下的同色格不唯一，不能写成可见对子相消' :
        '网络不满足逐对相消：来源线索的浅深子组必须两两不交且都落在目标零线索内');
    const chosen = candidates[0];

    const proofIndexByCell = new Map(base.clues.map((clue, index) => [clue.cell, index]));
    const pairs = chosen.sources
      .map(source => ({
        clue: { ...source.clue },
        proofIndex: proofIndexByCell.get(source.clue.cell),
        light: source.light.slice(),
        dark: source.dark.slice(),
        fixed: source.fixed,
        fixedLight: source.lightFlags,
        fixedDark: source.darkFlags,
        sourceRecordIndex: 0,
      }))
      .sort((a, b) => a.proofIndex - b.proofIndex);
    const remaining = chosen.remaining.slice();
    const remainderClue = {
      clue: { ...chosen.targetRelation.clue },
      proofIndex: proofIndexByCell.get(chosen.targetRelation.clue.cell),
      light: chosen.targetRelation.light.slice(),
      dark: chosen.targetRelation.dark.slice(),
      fixed: chosen.targetRelation.fixed,
      fixedLight: chosen.targetRelation.lightFlags,
      fixedDark: chosen.targetRelation.darkFlags,
    };
    const targetAfter = valuesOf(entry.after);
    const expectedAfter = base.initial.slice();
    for (const cell of remaining) expectedAfter[cell] = SAFE;
    if (!sameState(targetAfter, expectedAfter))
      fail('n-network-cancel 的 after 不只把余下同色格定为空');

    const pages = splitPairs(pairs);
    return {
      variant: 'v1',
      initial: base.initial.slice(),
      clues: base.clues.slice(),
      target: { ...proof.target },
      pairs,
      remainderClue,
      remaining,
      remainingColor: chosen.remainingColor,
      network: {
        ordered,
        groups: recomputed.groups,
        fixed: recomputed.fixed,
        pin,
        entry,
      },
      assignments: [
        ...pages.map(page => ({
          kind: 'source-pairs', pairs: page, recordIndices: [0],
        })),
        { kind: 'zero-fill', recordIndices: [0] },
      ],
      coveredSteps: [0],
      trace,
    };
  }

  function relationFromBalance(proof, base, entry) {
    const step = entry.step;
    if (!sameObject(Object.keys(step.args || {}), ['clue']) ||
        !clueObject(step.args.clue) || step.args.clue.value !== 0)
      fail('n.color-balance 参数无效');
    const clue = { cell: step.args.clue.cell, value: step.args.clue.value };
    if (!base.clues.some(item => item.cell === clue.cell && item.value === 0))
      fail('n.color-balance 读取了未授权线索');
    const relation = relationForClue(base.N, base.initial, base.adj, clue);
    if (relation.fixed !== 0)
      fail('零线索周围的已知旗在两色中不平衡');
    if (!relation.light.length || !relation.dark.length)
      fail('零线索没有形成浅深两侧未定格');
    const claims = step.claims;
    if (!Array.isArray(claims) || claims.length !== 1 ||
        !Number.isInteger(claims[0]?.id))
      fail('n.color-balance 必须恰有一个命题');
    const prop = claims[0].prop, body = prop?.body;
    if (prop?.theory !== 'color-difference' || !body ||
        body.side !== 'exact' || body.value !== 0 ||
        !sameCells(body.positive, relation.light) ||
        !sameCells(body.negative, relation.dark))
      fail('n.color-balance 的浅深格组与盘面重算不一致');
    const allowedReads = [
      { cell: clue.cell, val: 0 },
      ...relation.lightFlagCells.map(cell => ({ cell, val: MINE })),
      ...relation.darkFlagCells.map(cell => ({ cell, val: MINE })),
    ].sort((a, b) => a.cell - b.cell);
    const actualReads = Array.isArray(entry.reads) ? entry.reads : [];
    const normalizedReads = actualReads.map(read => ({ cell: read.cell, val: read.val }))
      .sort((a, b) => a.cell - b.cell);
    if (stable(normalizedReads) !== stable(allowedReads))
      fail('n.color-balance 读取了授权零线索以外的读数');
    return {
      kind: 'balance',
      stepIndex: entry.index,
      clue,
      light: relation.light.slice(),
      dark: relation.dark.slice(),
      fixed: relation.fixed,
      fixedLight: relation.lightFlags,
      fixedDark: relation.darkFlags,
      lightFlags: relation.lightFlags,
      darkFlags: relation.darkFlags,
      prop,
      ref: propRef(entry.scope ?? 'root', claims[0].id),
    };
  }

  function claimOf(step) {
    if (!step || step.kind !== 'operator' || !Array.isArray(step.claims) ||
        step.claims.length !== 1)
      fail('算子步骤必须恰有一个结论');
    const claim = step.claims[0];
    if (!Number.isInteger(claim?.id) || !claim?.prop)
      fail('算子命题缺少 id 或内容');
    return claim;
  }

  function checkEntryFacts(entry, claim) {
    if (!Array.isArray(entry.facts) || entry.facts.length !== 1 ||
        entry.facts[0].kind !== 'prop' ||
        entry.facts[0].id !== claim.id ||
        stable(entry.facts[0].content) !== stable(claim.prop))
      fail('重放 entry.facts 与步骤命题不一致');
  }

  function analyzeV2(proof, base, envelope) {
    const { trace, entries } = envelope;
    const published = new Map();
    const balances = [];
    const combines = [];
    const tights = [];
    let fill = null;

    function resolvePremises(entry) {
      const refs = entry.step.premises;
      if (!Array.isArray(refs)) fail('算子缺少 premises');
      const resolved = entry.premises || [];
      if (!Array.isArray(resolved) || resolved.length !== refs.length)
        fail('重放 premises 数量与步骤不一致');
      return refs.map((ref, index) => {
        if (stable(ref) !== stable(resolved[index]?.ref))
          fail('重放 premises 引用不匹配');
        const item = published.get(refKey(ref));
        if (item) {
          if (resolved[index].prop &&
              stable(resolved[index].prop) !== stable(item.content))
            fail('重放前提内容与已发布命题不一致');
          return item;
        }
        if (ref?.kind === 'total') fail('不接受总雷数前提');
        fail('步骤读取了前文没有发布的命题');
      });
    }

    for (let index = 0; index < entries.length; index++) {
      const entry = entries[index], step = entry.step;
      const before = valuesOf(entry.before), after = valuesOf(entry.after);
      if (!sameState(before, base.initial))
        fail('算子阶段不得改变盘面，或出现额外定格');
      if ((step.children || []).length) fail('步骤不能包含分支');
      if (step.kind === 'operator' && step.op === 'n.color-balance') {
        if (!Array.isArray(step.premises) || step.premises.length)
          fail('n.color-balance 不能有前提');
        const record = relationFromBalance(proof, base, entry);
        record.stepIndex = index;
        const claim = claimOf(step);
        checkEntryFacts(entry, claim);
        if (balances.some(item => item.clue.cell === record.clue.cell))
          fail('同一条线索被重复计算');
        record.outputRef = propRef(entry.scope ?? 'root', claim.id);
        balances.push(record);
        published.set(refKey(record.outputRef), {
          content: claim.prop, record, ref: record.outputRef,
        });
        if (!sameState(after, before)) fail('平衡步骤提前定格');
        continue;
      }
      if (step.kind === 'operator' && step.op === 'group-parity.combine') {
        if (!sameObject(step.args, { clues: [] }))
          fail('group-parity.combine 只能合并已发布的平衡/组命题');
        const premises = resolvePremises(entry);
        if (premises.length < 2) fail('合并步骤至少需要两个来源');
        const types = premises.map(item => item.content?.theory);
        if (types.some(type => !['color-difference', 'group-parity'].includes(type)))
          fail('合并步骤引用了未解释的命题类型');
        let value = 0;
        const cellSet = new Set();
        const lineage = [];
        for (const item of premises) {
          if (item.content.theory === 'color-difference') {
            if (!item.record || item.record.kind !== 'balance' ||
                stable(item.record.prop) !== stable(item.content))
              fail('颜色差不是由已说明的 n.color-balance 生产');
            const fixedPositive = item.record.light.filter(cell => base.initial[cell] === MINE).length;
            const fixedNegative = item.record.dark.filter(cell => base.initial[cell] === MINE).length;
            const parity = (item.content.body.value - fixedPositive + fixedNegative) & 1;
            value ^= parity;
            for (const cell of [...item.record.light, ...item.record.dark])
              if (cellSet.has(cell)) cellSet.delete(cell); else cellSet.add(cell);
            lineage.push(item.record);
          } else {
            if (!item.record || item.record.kind !== 'combine' ||
                stable(item.record.prop) !== stable(item.content))
              fail('组命题不是由已说明的 group-parity.combine 生产');
            value ^= item.record.value;
            for (const cell of item.record.cells)
              if (cellSet.has(cell)) cellSet.delete(cell); else cellSet.add(cell);
            lineage.push(...item.record.lineage);
          }
        }
        const claim = claimOf(step);
        const body = claim.prop?.body;
        if (claim.prop?.theory !== 'group-parity' || !body ||
            body.value !== value || !sameCells(body.cells, sorted([...cellSet])))
          fail('group-parity.combine 的格组或奇偶结论与独立重算不一致');
        checkEntryFacts(entry, claim);
        const record = {
          kind: 'combine',
          stepIndex: index,
          cells: sorted([...cellSet]),
          value,
          lineage,
          prop: claim.prop,
          outputRef: propRef(entry.scope ?? 'root', claim.id),
        };
        combines.push(record);
        published.set(refKey(record.outputRef), {
          content: claim.prop, record, ref: record.outputRef,
        });
        if (!sameState(after, before)) fail('合并步骤提前定格');
        continue;
      }
      if (step.kind === 'operator' && step.op === 'group-parity.tight') {
        if (!sameObject(step.args || {}, {}))
          fail('group-parity.tight 参数无效');
        const premises = resolvePremises(entry);
        if (premises.length !== 1 || premises[0].content?.theory !== 'group-parity')
          fail('当前视图只接受由单个组命题收束出的余下同色格');
        const source = premises[0];
        if (!source.record || source.record.kind !== 'combine')
          fail('group-parity.tight 的组命题来源未解释');
        const len = source.record.cells.length;
        const parity = source.record.value;
        const first = parity & 1;
        const last = len - ((len - parity) & 1);
        if (!len || first !== last || first !== 0)
          fail('余下同色格不能由这条奇偶关系直接全定为空');
        const claim = claimOf(step), body = claim.prop?.body;
        if (claim.prop?.theory !== 'count' || !body ||
            body.side !== 'exact' || body.value !== 0 ||
            !sameCells(body.cells, source.record.cells))
          fail('group-parity.tight 的结论不是余下同色格恰有零雷');
        checkEntryFacts(entry, claim);
        const record = {
          kind: 'tight',
          stepIndex: index,
          cells: source.record.cells.slice(),
          value: 0,
          sourceRecord: source.record,
          sourceRef: source.ref,
          prop: claim.prop,
          outputRef: propRef(entry.scope ?? 'root', claim.id),
        };
        tights.push(record);
        published.set(refKey(record.outputRef), {
          content: claim.prop, record, ref: record.outputRef,
        });
        if (!sameState(after, before)) fail('收束步骤提前定格');
        continue;
      }
      if (step.kind === 'derive' && step.rule?.type === 'count-fill') {
        if (fill) fail('count-fill 只能出现一次');
        if (index !== entries.length - 1)
          fail('count-fill 必须是最后一步');
        const rule = step.rule;
        if (!sameObject(Object.keys(rule).sort(), ['from', 'type']) ||
            !rule.from || !Array.isArray(step.conclusions))
          fail('count-fill 必须只引用一条已收束计数');
        const tight = tights.find(item =>
          refKey(item.outputRef) === refKey(rule.from));
        if (!tight) fail('count-fill 没有引用当前组链的 count 结论');
        const cells = tight.cells;
        if (!conclusionsMatch(step.conclusions, cells))
          fail('count-fill 结论不是余下同色格全部为空');
        const expectedAfter = base.initial.slice();
        for (const cell of cells) expectedAfter[cell] = SAFE;
        if (!sameState(after, expectedAfter))
          fail('count-fill 的 after 不只填了余下同色格');
        fill = {
          kind: 'fill',
          stepIndex: index,
          cells: cells.slice(),
          tight,
          ref: rule.from,
          entry,
        };
        continue;
      }
      fail('v2 只接受 n.color-balance、group-parity.combine、group-parity.tight 和 count-fill');
    }

    if (tights.length !== 1 || !fill || fill.tight !== tights[0])
      fail('v2 组链必须恰有一个收束和一个 count-fill 终点');
    if (balances.length !== base.clues.length ||
        base.clues.some(clue => !balances.some(item =>
          item.clue.cell === clue.cell && item.clue.value === clue.value)))
      fail('v2 组链没有恰好使用全部授权零线索');
    const proofIndexByCell = new Map(base.clues.map((clue, index) => [clue.cell, index]));

    // Each published fact has one consumer in the readable chain.  Reusing a
    // fact twice would hide a repeated cancellation behind the same label.
    const consumers = new Map();
    for (const combine of combines) {
      const entry = entries[combine.stepIndex];
      const refs = entry.step.premises || [];
      for (const ref of refs) {
        const key = refKey(ref);
        consumers.set(key, (consumers.get(key) || 0) + 1);
      }
    }
    const tightRef = tights[0].sourceRef;
    consumers.set(refKey(tightRef), (consumers.get(refKey(tightRef)) || 0) + 1);
    for (const balance of balances) {
      if (consumers.get(refKey(balance.outputRef)) !== 1)
        fail('每条平衡结论必须恰好进入一次可读相消链');
    }
    for (const combine of combines) {
      if (consumers.get(refKey(combine.outputRef)) !== 1)
        fail('每个中间组结论必须恰好被后续使用一次');
    }

    const finalCombine = tights[0].sourceRecord;
    if (!finalCombine || finalCombine.kind !== 'combine')
      fail('收束结论没有接到可读的组命题');
    const leafIds = finalCombine.lineage.map(item => item.stepIndex);
    const allBalanceSteps = balances.map(item => item.stepIndex).sort((a, b) => a - b);
    if (stable(leafIds.slice().sort((a, b) => a - b)) !== stable(allBalanceSteps))
      fail('最终组命题没有恰好沿用全部平衡结论一次');
    if (finalCombine.value !== 0 || !sameCells(finalCombine.cells, tights[0].cells))
      fail('最终组命题与收束的余下同色格不一致');

    const candidates = [];
    for (const targetBalance of balances) {
      const sources = balances.filter(item => item !== targetBalance);
      if (!sources.length) continue;
      let valid = true;
      const pairLists = [];
      for (const source of sources) {
        if (!source.light.length || !source.dark.length ||
            !isSubset(source.light, targetBalance.light) ||
            !isSubset(source.dark, targetBalance.dark)) {
          valid = false;
          break;
        }
        pairLists.push(source.light, source.dark);
      }
      if (!valid || !disjointAll(pairLists)) continue;
      const removedLight = pairLists.filter((_, index) => index % 2 === 0).flat();
      const removedDark = pairLists.filter((_, index) => index % 2 === 1).flat();
      const restLight = minus(targetBalance.light, removedLight);
      const restDark = minus(targetBalance.dark, removedDark);
      const onlyLight = restLight.length > 0 && restDark.length === 0;
      const onlyDark = restDark.length > 0 && restLight.length === 0;
      if (!onlyLight && !onlyDark) continue;
      const remaining = onlyLight ? restLight : restDark;
      if (!remaining.length || !sameCells(remaining, tights[0].cells) ||
          !remaining.includes(proof.target.cell)) continue;
      if (!sameState(valuesOf(entries.at(-1).after),
        (() => {
          const state = base.initial.slice();
          for (const cell of remaining) state[cell] = SAFE;
          return state;
        })())) continue;

      // Every combine must be the independent symmetric union of the
      // balance facts in its lineage.  Source-only combines are unions of
      // complete equal pairs; target combines subtract those pairs from the
      // target zero clue and leave its remaining light/dark groups.
      let combineOK = true;
      for (const combine of combines) {
        const leaves = combine.lineage;
        const sourceLeaves = leaves.filter(leaf => leaf !== targetBalance);
        const targetSeen = leaves.includes(targetBalance);
        if (new Set(leaves.map(item => item.stepIndex)).size !== leaves.length) {
          combineOK = false;
          break;
        }
        if (leaves.some(leaf => leaf !== targetBalance && !sources.includes(leaf))) {
          combineOK = false;
          break;
        }
        let expected;
        if (!targetSeen) {
          expected = sorted(sourceLeaves.flatMap(leaf => [...leaf.light, ...leaf.dark]));
        } else {
          const targetCells = [...targetBalance.light, ...targetBalance.dark];
          const cancelled = new Set(sourceLeaves.flatMap(leaf => [...leaf.light, ...leaf.dark]));
          expected = sorted(targetCells.filter(cell => !cancelled.has(cell)));
        }
        if (!sameCells(combine.cells, expected) ||
            combine.cells.length && expected.length === 0) {
          combineOK = false;
          break;
        }
      }
      if (!combineOK) continue;
      candidates.push({
        targetBalance, sources, remaining,
        remainingColor: onlyLight ? 'light' : 'dark',
        finalCombine,
      });
    }
    if (candidates.length !== 1)
      fail(candidates.length ?
        'v2 链的余下同色格不唯一，不能写成逐对相消' :
        'v2 组链不满足逐对相消：来源浅深组必须两两不交并落在目标零线索内');
    const chosen = candidates[0];
    const pairs = chosen.sources.map(source => ({
      clue: { ...source.clue },
      proofIndex: proofIndexByCell.get(source.clue.cell),
      light: source.light.slice(),
      dark: source.dark.slice(),
      fixed: source.fixed,
      fixedLight: source.lightFlags,
      fixedDark: source.darkFlags,
      sourceRecordIndex: source.stepIndex,
    })).sort((a, b) => a.proofIndex - b.proofIndex);
    const remaining = chosen.remaining.slice();
    const targetBalance = chosen.targetBalance;
    const targetClue = {
      clue: { ...targetBalance.clue },
      proofIndex: proofIndexByCell.get(targetBalance.clue.cell),
      light: targetBalance.light.slice(),
      dark: targetBalance.dark.slice(),
      fixed: targetBalance.fixed,
      fixedLight: targetBalance.lightFlags,
      fixedDark: targetBalance.darkFlags,
    };
    const targetStep = targetBalance.stepIndex;
    const assignments = [];
    const pages = splitPairs(pairs);
    pages.forEach(page => {
      const indices = [];
      for (const pair of page) {
        const source = chosen.sources.find(item => item.clue.cell === pair.clue.cell);
        indices.push(source.stepIndex);
      }
      assignments.push({ kind: 'source-pairs', pairs: page, recordIndices: sorted(indices) });
    });
    // The final card again displays every source pair, so all intermediate
    // combinations belong there.  No later page has to ask the reader to
    // turn back to an earlier source card.
    const finalIndices = sorted([
      targetStep,
      ...combines.map(item => item.stepIndex),
      tights[0].stepIndex,
      fill.stepIndex,
    ]);
    assignments.push({ kind: 'zero-fill', pairs: [], recordIndices: finalIndices });
    const covered = assignments.flatMap(item => item.recordIndices).sort((a, b) => a - b);
    if (!Array.isArray(covered) || covered.length !== entries.length ||
        covered.some((value, index) => value !== index))
      fail('v2 图卡规划没有恰好覆盖全部重放步骤');

    return {
      variant: 'v2',
      initial: base.initial.slice(),
      clues: base.clues.slice(),
      target: { ...proof.target },
      pairs,
      remainderClue: targetClue,
      remaining,
      remainingColor: chosen.remainingColor,
      targetStep: targetBalance.stepIndex,
      balances,
      combines,
      tight: tights[0],
      fill,
      finalCombine,
      assignments,
      coveredSteps: covered,
      trace,
    };
  }

  function splitPairs(pairs) {
    if (pairs.length <= MAX_PAIRS_PER_PAGE) return [pairs.slice()];
    const pages = [];
    let left = pairs.length;
    let cursor = 0;
    while (left > 0) {
      // Prefer pages of 2-3 pairs; never leave a single isolated pair.
      const take = left === 4 ? 2 : left >= 3 ? 3 : left;
      pages.push(pairs.slice(cursor, cursor + take));
      cursor += take;
      left -= take;
    }
    return pages;
  }

  function analyze(proof, trace) {
    validateEnvelope(proof);
    const base = boardContext(proof);
    const envelope = checkTrace(proof, trace);
    if (proof.version === 2) return analyzeV2(proof, base, envelope);
    return analyzeV1(proof, base, envelope);
  }

  function inspect(proof, trace) {
    try {
      return { ok: true, info: analyze(proof, trace) };
    } catch (error) {
      return { ok: false, error: error?.message || String(error) };
    }
  }

  const FIGURE_LEGEND = '<div style="margin-top:6px;font-size:12px;line-height:1.5;opacity:.9">' +
    '蓝底为浅色，橙底为深色；同一字母的格属于同一组。</div>';
  const PARITY_COLOR = Object.freeze({ light: 'blue', dark: 'orange' });

  function groupCode(index) {
    let value = index;
    let text = '';
    do {
      text = String.fromCharCode(65 + (value % 26)) + text;
      value = Math.floor(value / 26) - 1;
    } while (value >= 0);
    return text;
  }

  function cellsKey(cells) {
    return sorted(cells).join(',');
  }

  function buildGroupPlan(info) {
    const plan = new Map();
    let nextLabel = 0;
    const add = (cells, parity) => {
      if (!Array.isArray(cells) || !cells.length)
        fail('图卡引用了空的浅深组');
      const key = cellsKey(cells);
      if (plan.has(key)) {
        if (plan.get(key).parity !== parity)
          fail('同一格组不能同时属于浅色和深色');
        return plan.get(key);
      }
      const entry = {
        cells: cells.slice(),
        parity,
        color: PARITY_COLOR[parity],
        label: groupCode(nextLabel++),
      };
      plan.set(key, entry);
      return entry;
    };
    // A is reserved for the target and for the whole remaining same-color
    // group.  Source pairs follow as B/C, D/E, ...
    add(info.remaining, info.remainingColor);
    for (const pair of info.pairs) {
      add(pair.light, 'light');
      add(pair.dark, 'dark');
    }
    return plan;
  }

  function groupMeta(plan, cells) {
    const entry = plan.get(cellsKey(cells));
    if (!entry) fail('图卡没有为格组确定字母和浅深颜色');
    return entry;
  }

  function groupWords(entry) {
    const colorName = colorWord(entry.parity);
    return entry.cells.length === 1
      ? `${colorName}格<b>${entry.label}</b>`
      : `${colorName}<b>${entry.label}</b>区`;
  }

  function balanceWords(fixedLight, fixedDark) {
    return fixedLight === 0 && fixedDark === 0
      ? '周围没有旗'
      : '周围浅、深两色的旗一样多';
  }

  function colorWord(color) {
    return color === 'light' ? '浅色' : '深色';
  }

  function decorateCard(card, plan, groups) {
    const letters = new Map(), colors = new Map();
    const singles = new Set(), multi = [];
    for (const entry of groups) {
      for (const cell of entry.cells) {
        if (letters.has(cell) && letters.get(cell) !== entry.label)
          fail('同一格不能同时标成两个字母');
        if (colors.has(cell) && colors.get(cell) !== entry.color)
          fail('同一格不能同时属于浅色和深色');
        letters.set(cell, entry.label);
        colors.set(cell, entry.color);
      }
      if (entry.cells.length === 1) singles.add(entry.cells[0]);
      else multi.push(entry.cells.slice());
    }
    // ProofWriter exposes these two maps on each card.  Supplying the
    // light/dark background here keeps the shared Writer untouched while
    // making B/C (and every multi-cell group) directly checkable on board.
    card.opts.letters = letters;
    card.opts.regionColors = colors;
    card.references.singles = [...singles].sort((a, b) => a - b);
    card.references.groups = multi;
    card.groups = groups.map(entry => ({
      cells: entry.cells.slice(),
      parity: entry.parity,
      color: entry.color,
      label: entry.label,
    }));
  }

  function renderSourceCards(info, plan, writer, start) {
    const pages = info.pairs.length ? splitPairs(info.pairs) : [];
    const cards = [];
    let pagePlanIndex = 0;
    for (let pageIndex = 0; pageIndex < pages.length; pageIndex++) {
      const page = pages[pageIndex];
      const assignment = info.assignments[pagePlanIndex++];
      const stepIndices = assignment?.recordIndices || [];
      const isLastSource = pageIndex === pages.length - 1;
      const pageGroups = page.flatMap(pair => [
        groupMeta(plan, pair.light),
        groupMeta(plan, pair.dark),
      ]);
      const card = writer.card({
        number: start + cards.length,
        before: info.initial.slice(),
        conclusions: [],
        reserved: [],
        css: 'n-zero-pairs n-zero-pairs-sources',
        describe(api) {
          const pairLines = page.map(pair => {
            const light = groupWords(groupMeta(plan, pair.light));
            const dark = groupWords(groupMeta(plan, pair.dark));
            const clue = api.clue(pair.clue.cell);
            return `${clue}${balanceWords(pair.fixedLight, pair.fixedDark)}；` +
              `它看到的${light}和${dark}雷数相同。`;
          });
          const targetClue = api.clue(info.remainderClue.clue.cell);
          const title = page.length === 1
            ? '一对浅深格各自雷数相同'
            : `${page.length === 2 ? '两' : '三'}对浅深格各自雷数相同`;
          const lines = [
            `按${api.wiki('n-color-network', '零线索两色雷数相同')}，一条 0 线索看到的浅、深两色雷数相同。`,
            ...pairLines,
            `这些对子都在${targetClue}周围。`,
          ];
          if (!isLastSource && pageIndex + 1 < pages.length)
            lines.push('后面各页会继续列出其余对子。');
          return { title, text: lines, figureCaption: FIGURE_LEGEND };
        },
      });
      card.before = info.initial.slice();
      card.scope = 'root';
      card.role = 'source-pairs';
      card.recordIndices = stepIndices.slice();
      card.pairCount = page.length;
      card.pairs = page.map(pair => ({
        clue: pair.clue.cell,
        proofIndex: pair.proofIndex,
        light: pair.light.slice(),
        dark: pair.dark.slice(),
        lightLabel: groupMeta(plan, pair.light).label,
        darkLabel: groupMeta(plan, pair.dark).label,
      }));
      card.after = card.after || info.initial.slice();
      decorateCard(card, plan, pageGroups);
      cards.push(card);
    }
    return { cards, nextPlan: pagePlanIndex };
  }

  function renderRemainderCard(info, plan, writer, number, assignment) {
    const remaining = info.remaining.slice();
    const remainingColor = info.remainingColor;
    const targetClue = info.remainderClue;
    const remainderGroup = groupMeta(plan, remaining);
    const card = writer.card({
      number,
      before: info.initial.slice(),
      conclusions: remaining.map(cell => ({ cell, val: SAFE })),
      reserved: [],
      css: 'n-zero-pairs n-zero-pairs-fill',
      describe(api) {
        const remainingWords = groupWords(remainderGroup);
        const remainingShort = remaining.length === 1
          ? `<b>${remainderGroup.label}</b>`
          : `<b>${remainderGroup.label}</b>区`;
        const targetBadge = api.clue(targetClue.clue.cell);
        const otherColor = remainingColor === 'light' ? '深色' : '浅色';
        const remainingColorName = colorWord(remainingColor);
        const pairPhrases = info.pairs.map(pair => {
          const clue = api.clue(pair.clue.cell);
          const light = groupWords(groupMeta(plan, pair.light));
          const dark = groupWords(groupMeta(plan, pair.dark));
          return `${clue}的${light}和${dark}雷数相同`;
        });
        const title = remaining.length === 1
          ? `${remainingShort}为空`
          : '余下的同色格全为空';
        const lines = [
          `${targetBadge}看到的${remainingColorName}和${otherColor}总雷数相同。`,
          `${pairPhrases.join('；')}。`,
          `上述格连同${remainingWords}正好覆盖${targetBadge}周围的全部未定格。` +
            `把每一对浅深格一起略去，只剩${remainingWords}，${otherColor}没有未定格。`,
          `${targetBadge}${balanceWords(targetClue.fixedLight, targetClue.fixedDark)}，` +
            `所以${remainingShort}不能放雷，${remaining.length === 1 ? '为空' : '全为空'}。`,
        ];
        return { title, text: lines, figureCaption: FIGURE_LEGEND };
      },
    });
    card.before = info.initial.slice();
    card.scope = 'root';
    card.role = 'zero-fill';
    card.recordIndices = assignment.recordIndices.slice();
    card.remaining = remaining.slice();
    card.remainingColor = remainingColor;
    card.after = card.after || info.initial.slice();
    decorateCard(card, plan, [
      ...info.pairs.flatMap(pair => [
        groupMeta(plan, pair.light),
        groupMeta(plan, pair.dark),
      ]),
      remainderGroup,
    ]);
    return card;
  }

  function render(proof, trace, options = {}) {
    const info = analyze(proof, trace);
    const plan = buildGroupPlan(info);
    const writer = options.writer || View.createProofWriter(proof);
    const start = Number.isInteger(options.number) ? options.number : 1;
    const source = renderSourceCards(info, plan, writer, start);
    const cards = source.cards.slice();
    const finalPlan = info.assignments[source.nextPlan];
    if (!finalPlan || finalPlan.kind !== 'zero-fill')
      fail('缺少余下同色格的终点卡');
    const remainderCard = renderRemainderCard(
      info, plan, writer, start + cards.length, finalPlan);
    cards.push(remainderCard);
    const covered = [...new Set(cards.flatMap(card => card.recordIndices || []))]
      .sort((a, b) => a - b);
    if (stable(covered) !== stable(info.coveredSteps))
      fail('图卡没有恰好覆盖全部已重放步骤');
    const entries = info.trace.steps;
    const finalAfter = valuesOf(entries.at(-1).after);
    const letters = new Map(), colors = new Map();
    for (const card of cards) {
      if (card.role === 'source-pairs') {
        if (!sameState(card.before, info.initial) ||
            !sameState(card.after, info.initial))
          fail('来源对子卡不能提前改变盘面');
      } else if (!sameState(card.before, info.initial) ||
          !sameState(card.after, finalAfter))
        fail('最后一张卡的 before/after 与重放终点不一致');
      if (!Array.isArray(card.recordIndices) || !card.recordIndices.length ||
          card.recordIndices.some(index => !Number.isInteger(index) ||
            index < 0 || index >= entries.length))
        fail('图卡没有对应到有效的重放步骤');
      if (!card.references.clues.includes(info.remainderClue.clue.cell) ||
          !card.opts.clueBadges.has(info.remainderClue.clue.cell))
        fail('图卡没有标出余下零线索的来源编号');
      if (!String(card.figureCaption || '').includes('蓝底为浅色') ||
          !String(card.figureCaption || '').includes('橙底为深色'))
        fail('图下必须注明蓝底浅色、橙底深色');
      if (card.role === 'zero-fill') {
        for (const pair of info.pairs) {
          if (!card.references.clues.includes(pair.clue.cell) ||
              !card.opts.clueBadges.has(pair.clue.cell))
            fail('余下卡没有沿用来源线索编号');
        }
        for (const cell of info.remaining)
          if (card.after[cell] !== SAFE)
            fail('最后一张卡没有把余下的同色格全部定为空');
        if (card.after[proof.target.cell] !== SAFE)
          fail('最后一张卡没有把目标格定为空');
        if (!/[为空全]{2,}/.test(String(card.title).replace(/<[^>]*>/g, '')))
          fail('最后一张卡标题没有直接写出全空结论');
      } else if (!/雷数相同/.test(String(card.title).replace(/<[^>]*>/g, '')))
        fail('来源卡标题没有直接写出雷数相同结论');
      if (!Array.isArray(card.groups) || !card.groups.length)
        fail('图卡没有记录参与推理的浅深组');
      const expectedCells = new Set(card.groups.flatMap(group => group.cells));
      for (const group of card.groups) {
        const expectedColor = PARITY_COLOR[group.parity];
        if (group.color !== expectedColor)
          fail('浅色组必须是蓝底、深色组必须是橙底');
        for (const cell of group.cells) {
          if (card.opts.letters.get(cell) !== group.label)
            fail('参与推理的格没有标出对应字母');
          if (card.opts.regionColors.get(cell) !== expectedColor)
            fail('参与推理的格没有标出正确浅深底色');
        }
      }
      if (card.opts.letters.size !== expectedCells.size ||
          [...card.opts.letters.keys()].some(cell => !expectedCells.has(cell)))
        fail('图卡给未参与本卡推理的格子加了字母');
      if (card.opts.regionColors.size !== expectedCells.size ||
          [...card.opts.regionColors.keys()].some(cell => !expectedCells.has(cell)))
        fail('图卡给未参与本卡推理的格子染了底色');
      for (const [cell, letter] of card.opts.letters) {
        if (letters.has(cell) && letters.get(cell) !== letter)
          fail('同一格在不同卡上的字母发生变化');
        letters.set(cell, letter);
      }
      for (const [cell, color] of card.opts.regionColors) {
        if (colors.has(cell) && colors.get(cell) !== color)
          fail('同一格在不同卡上的底色发生变化');
        colors.set(cell, color);
      }
      const plain = String(card.title + ' ' + card.text).replace(/<[^>]*>/g, '');
      if (/undefined|NaN|\u0001|\u0002/.test(plain))
        fail('图卡含有未解析标记');
      if (/组\s*[A-Z]/u.test(plain))
        fail('图卡不得把单格或格组写成“组B”');
      if (/(假设|反证|分类|枚举|矛盾|名额|容量|联立|模\s*2|r\s*\+\s*c|[=+≤≥−×÷])/u.test(plain))
        fail('图卡含有不适合读者复述的术语或算式：' + plain);
      if (/[?？]\s*$/u.test(String(card.title).replace(/<[^>]*>/g, '')))
        fail('图卡标题必须是结论而不是问句');
    }
    const html = writer.html(proof, cards, options.assumedCells || []);
    if (!/proof-wiki\.html#n-color-network/.test(html))
      fail('图卡没有链接到 n-color-network Wiki 条目');
    return {
      writer,
      info,
      cards,
      html,
      text: writer.text(cards),
    };
  }

  return Object.freeze({
    VARIANT,
    analyze,
    inspect,
    render,
    stable,
  });
});
