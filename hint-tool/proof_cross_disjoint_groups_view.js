/*
 * Strict, complete reader for a single legacy x-network certificate that
 * directly counts pairwise-disjoint [X] groups.
 *
 * Theorem:
 *   For every authorized [X] clue, remove the clue cell, known-safe cells and
 *   known mines from its cross.  If the remaining unknown cells are a
 *   nonempty group G_i and the clue needs r_i more mines, each G_i has
 *   exactly r_i mines.  When the groups are pairwise disjoint and
 *   sum(r_i) equals the whole board's remaining mine count, every unknown
 *   cell outside their union is safe.
 *
 * The public certificate still verifies the x-network step.  This view never
 * trusts rule.groups, rule.pins or a model search: it rebuilds every group
 * with Engine.crossRegion, derives every r_i from authorized clues and known
 * board facts, and checks the total authorization directly.  A complete,
 * field-for-field public trace must be supplied to every entry point.
 * Normally this produces two cards: every group's exact count, then the
 * outside-safe conclusion. Four groups per count card is an independent
 * display-only pagination budget, not a mathematical upper bound on groups:
 * arbitrary group counts are paged without crowding their source clues. The final card lists
 * every group's required mines as countable flags in a compact table. For the
 * game's reach-two [X] cross, one group has at most eight non-centre cells.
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
    root.HintProofCrossDisjointGroupsView = factory(
      root.HintEngine,
      root.HintProofCore,
      root.HintProofView,
      root.HintProofCertificate
    );
})(typeof self !== 'undefined' ? self : this, function (Engine, Core, View, Certificate) {
  'use strict';

  const { UNK, SAFE, MINE } = Core;
  const VARIANT = 'x-cross-disjoint-groups';
  const RULE = 'x-network';
  const OTHER_RULES = [
    'conn', 'outside', 'quad', 'triple', 'multi', 'liar', 'wall',
    'cancellation', 'domino', 'p', 'e', 'snake', 'balance',
  ];
  const fail = message => { throw new Error('X 互不重叠组图卡：' + message); };
  const own = (value, key) => Object.prototype.hasOwnProperty.call(value, key);

  const sorted = cells => [...new Set(cells)].sort((a, b) => a - b);
  const plainObject = value => value !== null && typeof value === 'object' &&
    !Array.isArray(value) && !ArrayBuffer.isView(value) &&
    (Object.getPrototypeOf(value) === Object.prototype ||
      Object.getPrototypeOf(value) === null);

  function sameOwnFields(a, b) {
    const left = Reflect.ownKeys(a), right = Reflect.ownKeys(b);
    if (left.length !== right.length) return false;
    return left.every(key => {
      if (!right.includes(key)) return false;
      const da = Object.getOwnPropertyDescriptor(a, key);
      const db = Object.getOwnPropertyDescriptor(b, key);
      if (!da || !db ||
          da.enumerable !== db.enumerable ||
          da.configurable !== db.configurable) return false;
      const aData = own(da, 'value'), bData = own(db, 'value');
      if (aData !== bData) return false;
      if (aData)
        return da.writable === db.writable && same(da.value, db.value);
      return da.get === db.get && da.set === db.set;
    });
  }

  function same(a, b) {
    if (Object.is(a, b)) return true;
    if (a === null || b === null ||
        typeof a !== 'object' || typeof b !== 'object') return false;
    if (Array.isArray(a) || Array.isArray(b)) {
      if (!Array.isArray(a) || !Array.isArray(b) ||
          Object.getPrototypeOf(a) !== Object.getPrototypeOf(b) ||
          a.length !== b.length)
        return false;
      return sameOwnFields(a, b);
    }
    if (ArrayBuffer.isView(a) || ArrayBuffer.isView(b)) {
      if (!ArrayBuffer.isView(a) || !ArrayBuffer.isView(b) ||
          a.constructor !== b.constructor ||
          Object.getPrototypeOf(a) !== Object.getPrototypeOf(b))
        return false;
      if (Object.prototype.toString.call(a) === '[object DataView]') {
        if (a.byteLength !== b.byteLength || a.byteOffset !== b.byteOffset)
          return false;
        const au = new Uint8Array(a.buffer, a.byteOffset, a.byteLength);
        const bu = new Uint8Array(b.buffer, b.byteOffset, b.byteLength);
        if (!sameOwnFields(au, bu)) return false;
      } else if (a.length !== b.length) {
        return false;
      }
      return sameOwnFields(a, b);
    }
    if (!plainObject(a) || !plainObject(b) ||
        Object.getPrototypeOf(a) !== Object.getPrototypeOf(b)) return false;
    return sameOwnFields(a, b);
  }

  function standardArray(value) {
    if (!Array.isArray(value) ||
        Object.getPrototypeOf(value) !== Array.prototype) return false;
    const keys = Reflect.ownKeys(value);
    if (keys.length !== value.length + 1 || !keys.includes('length')) return false;
    const length = Object.getOwnPropertyDescriptor(value, 'length');
    if (!length || !own(length, 'value') ||
        length.value !== value.length || length.writable !== true ||
        length.enumerable !== false || length.configurable !== false)
      return false;
    for (let index = 0; index < value.length; index++) {
      const descriptor = Object.getOwnPropertyDescriptor(value, String(index));
      if (!descriptor || !own(descriptor, 'value') || descriptor.writable !== true ||
          descriptor.enumerable !== true || descriptor.configurable !== true)
        return false;
    }
    return keys.every(key => key === 'length' ||
      (typeof key === 'string' && /^(0|[1-9]\d*)$/.test(key) &&
        Number(key) < value.length));
  }

  function assertStrictPayload(value, label, active = new Set()) {
    if (value === null || typeof value !== 'object') {
      if (typeof value === 'function' || typeof value === 'symbol')
        fail(label + '含无法原样保留的字段值');
      return;
    }
    if (active.has(value)) fail(label + '含循环引用');
    active.add(value);
    try {
      if (Array.isArray(value)) {
        if (!standardArray(value))
          fail(label + '含不完整数组、数组洞或额外自有字段');
        for (let index = 0; index < value.length; index++)
          assertStrictPayload(value[index], label, active);
        return;
      }
      if (!plainObject(value))
        fail(label + '含 Date、Map、typed array 等非普通对象');
      for (const key of Reflect.ownKeys(value)) {
        if (typeof key !== 'string') fail(label + '含 symbol 字段');
        const descriptor = Object.getOwnPropertyDescriptor(value, key);
        if (!descriptor || !own(descriptor, 'value') ||
            descriptor.writable !== true || descriptor.enumerable !== true ||
            descriptor.configurable !== true)
          fail(label + '含访问器、不可枚举或不可写的自有字段');
        assertStrictPayload(descriptor.value, label, active);
      }
    } finally {
      active.delete(value);
    }
  }

  function exactClone(value, label) {
    let cloned;
    try {
      cloned = structuredClone(value);
    } catch (error) {
      fail(label + '无法结构化复制：' + (error?.message || String(error)));
    }
    if (!same(value, cloned))
      fail(label + '的原值与结构化复制结果不一致');
    return cloned;
  }

  const sameCells = (a, b) => Array.isArray(a) && Array.isArray(b) && same(a, b);
  const sameState = (a, b) => Array.isArray(a) && Array.isArray(b) && same(a, b);
  const valuesOf = value => Array.isArray(value) ? value : null;

  const validState = (state, n) => Array.isArray(state) && state.length === n &&
    state.every(value => value === UNK || value === SAFE || value === MINE);
  const knownMines = state =>
    state.reduce((sum, value) => sum + Number(value === MINE), 0);

  function handles(value) {
    if (typeof value === 'string') return value === RULE;
    if (!plainObject(value)) return false;
    if (value.kind === 'derive') return value.rule?.type === RULE;
    return value.rule?.type === RULE;
  }

  function mentionsNetwork(proof) {
    return Array.isArray(proof?.root?.steps) &&
      proof.root.steps.some(step => handles(step));
  }

  function assertPureCrossDirect(proof) {
    assertStrictPayload(proof, '证明');
    if (!plainObject(proof)) fail('证明为空');
    if (proof.version !== 1) fail('只支持承载 x-network 的 v1 完整直接证明');
    if (proof.mode !== 'direct' || proof.root?.direct !== true || proof.root?.assume !== null)
      fail('只支持无根反设的直接证明');
    if (proof.cross !== true) fail('证明没有启用 [X]');
    for (const key of OTHER_RULES)
      if (proof[key] === true) fail('证明混入了 [X] 之外的规则：' + key);
    if (Object.hasOwn(proof, 'imports') || Object.hasOwn(proof, 'assumptions') ||
        Object.hasOwn(proof, 'assume'))
      fail('证明不能夹带导入或假设');
    const N = proof.N, n = N * N;
    if (!Number.isSafeInteger(N) || N < 1 || !Core.validRows(N, proof.rows, false))
      fail('盘面行无效');
    const initial = Array.from(Core.parseRows(N, proof.rows, false));
    const declared = valuesOf(proof.facts);
    if (!validState(declared, n) || !sameState(declared, initial))
      fail('证明事实与盘面不符');
    if (!Core.validTarget(proof.target, n) || proof.target.value !== SAFE ||
        initial[proof.target.cell] !== UNK)
      fail('目标必须是未知安全格');
    if (!Number.isInteger(proof.total) || proof.total < 0 || proof.total > n)
      fail('缺少获准使用的全盘总雷数');
    if (!Array.isArray(proof.clues) || !proof.clues.length)
      fail('缺少授权线索表');
    const baseReach = proof.reach ?? 2;
    if (!Number.isInteger(baseReach) || baseReach < 1)
      fail('证明 reach 无效');
    const clues = proof.clues.map(clue => {
      if (!plainObject(clue) || !Number.isInteger(clue.cell) ||
          !Number.isInteger(clue.value))
        fail('授权线索格式无效');
      const reach = clue.reach ?? baseReach;
      if (!Number.isInteger(reach) || reach < 1)
        fail('授权线索 reach 无效');
      return { cell: clue.cell, value: clue.value, reach };
    });
    if (new Set(clues.map(clue => clue.cell)).size !== clues.length)
      fail('授权线索重复');
    const clueError = Core.clueEvidenceError(
      N, proof.rows, initial, clues.map(clue => ({ ...clue, cross: true })),
      false, false, false, false, true
    );
    if (clueError) fail('授权线索与盘面不符：' + clueError);
    return { N, n, initial, clues, baseReach, total: proof.total };
  }

  function fullPublicTrace(proof, supplied) {
    if (!plainObject(supplied) || !Array.isArray(supplied.steps))
      fail('必须提供完整公共 trace，不能传步骤片段或省略字段');
    assertStrictPayload(supplied, '提供的 trace');
    const candidate = exactClone(proof, '证明');
    const checked = Certificate.verifyProof(exactClone(candidate, '证明克隆'));
    if (!checked.ok) fail('公共 Certificate.verifyProof 失败：' + checked.errors.join('；'));
    const trace = checked.trace;
    assertStrictPayload(trace, '公共 trace');
    if (!same(supplied, trace))
      fail('提供的 trace 与公共 Certificate.verifyProof 的完整字段不一致');
    if (trace.status !== 'proved' || trace.scope !== 'root' ||
        trace.version !== proof.version)
      fail('公共 trace 不是完整的 root 直接证明');
    if ((trace.imports || []).length || (trace.assumptions || []).length ||
        (trace.children || []).length || trace.finish?.type !== 'goal')
      fail('完整 trace 含有导入、假设、分支或非 goal 终点');
    if (!Array.isArray(trace.steps) || trace.steps.length !== 1 ||
        !Array.isArray(proof.root.steps) || proof.root.steps.length !== 1)
      fail('只解释恰好一条 x-network 的直接证明，不接受额外步骤');
    const entry = trace.steps[0];
    if (!plainObject(entry) || entry.scope !== 'root' || entry.version !== proof.version ||
        entry.index !== 0 || (entry.children || []).length ||
        !same(entry.step, proof.root.steps[0]))
      fail('trace 步骤与唯一根步骤不一一对应');
    if (!handles(entry.step))
      fail('唯一根步骤不是 x-network');
    const used = Certificate.directGoalSteps(trace, proof.target);
    if (used.length !== 1 || used[0].index !== 0)
      fail('完整 trace 含有未用于目标结论的额外步骤');
    return { checked, trace, entry };
  }

  function sortedConclusions(list) {
    return list.map(item => ({ cell: item.cell, val: item.val }))
      .sort((a, b) => a.cell - b.cell);
  }

  function sameConclusions(actual, expected) {
    if (!standardArray(actual) || !standardArray(expected) ||
        actual.length !== expected.length) return false;
    const remaining = expected.slice();
    for (const item of actual) {
      const index = remaining.findIndex(candidate => same(item, candidate));
      if (index < 0) return false;
      remaining.splice(index, 1);
    }
    return remaining.length === 0;
  }

  function analyze(proof, suppliedTrace) {
    const base = assertPureCrossDirect(proof);
    if (!mentionsNetwork(proof)) fail('证明中没有 x-network 步骤');
    const replay = fullPublicTrace(proof, suppliedTrace);
    const entry = replay.entry;
    const step = entry.step;
    const rule = step.rule;
    if (!sameState(valuesOf(entry.before), base.initial) ||
        !sameState(valuesOf(replay.trace.before), base.initial))
      fail('公共 trace 的起点与盘面初始事实不符');
    if (replay.trace.target?.cell !== proof.target.cell ||
        replay.trace.target?.value !== proof.target.value)
      fail('公共 trace 的目标与证明目标不符');
    if (!Array.isArray(rule.clues) || rule.clues.length !== base.clues.length)
      fail('x-network 使用的线索没有与授权线索一一对应');
    const authorized = new Map(base.clues.map(clue => [clue.cell, clue]));
    const usedCells = new Set(), usedClues = [];
    for (const used of rule.clues) {
      if (!plainObject(used) || !Number.isInteger(used.cell) ||
          !Number.isInteger(used.value))
        fail('x-network 的线索引用格式无效');
      const allowed = authorized.get(used.cell);
      if (!allowed || used.value !== allowed.value)
        fail('x-network 使用了未授权或读数不符的线索');
      if (usedCells.has(used.cell))
        fail('x-network 的线索引用重复');
      usedCells.add(used.cell);
      usedClues.push({ ...allowed });
    }
    if (usedClues.length !== base.clues.length ||
        base.clues.some(clue => !usedCells.has(clue.cell)))
      fail('并非所有授权线索都参与了这个直接计数证明');
    if (rule.total !== base.total)
      fail('x-network 的总雷数与获准使用的总雷数不符');
    if (!Array.isArray(rule.groups) || !Array.isArray(rule.fixed) ||
        !Array.isArray(rule.pins) || !rule.pins.length)
      fail('旧 x-network 证书字段不完整');

    const groups = [];
    const fixed = [];
    const seen = new Map();
    for (let index = 0; index < usedClues.length; index++) {
      const clue = usedClues[index];
      const all = Engine.crossRegion(base.N, clue.cell, clue.reach);
      const cells = [], flags = [], knownSafe = [];
      for (const cell of all) {
        if (base.initial[cell] === MINE) flags.push(cell);
        else if (base.initial[cell] === SAFE) knownSafe.push(cell);
      }
      const unknown = sorted(all.filter(cell => base.initial[cell] === UNK));
      const need = clue.value - flags.length;
      if (!unknown.length)
        fail(`线索 ${index + 1} 去掉已知格后没有未定格组`);
      if (need < 0 || need > unknown.length)
        fail(`线索 ${index + 1} 无法直接确定未知组雷数`);
      for (const cell of unknown) {
        if (seen.has(cell)) {
          const other = seen.get(cell);
          fail(`线索 ${other + 1} 与线索 ${index + 1} 的未知组重叠，不能直接分别计数`);
        }
        seen.set(cell, index);
      }
      fixed.push(flags.length);
      groups.push({
        clue: { cell: clue.cell, value: clue.value, reach: clue.reach },
        all: sorted(all),
        cells: unknown,
        flags: sorted(flags),
        knownSafe: sorted(knownSafe),
        knownMines: flags.length,
        need,
        size: unknown.length,
      });
    }
    if (!same(rule.fixed, fixed))
      fail('证书的已知雷贡献与 Engine.crossRegion 重算不符');

    const union = sorted(groups.flatMap(group => group.cells));
    const unionSet = new Set(union);
    const outside = sorted(base.initial.flatMap((value, cell) =>
      value === UNK && !unionSet.has(cell) ? [cell] : []));
    if (!outside.includes(proof.target.cell))
      fail('目标不在互不重叠组之外');
    const boardKnown = knownMines(base.initial);
    const remaining = base.total - boardKnown;
    const required = groups.reduce((sum, group) => sum + group.need, 0);
    if (!Number.isInteger(remaining) || remaining < 0 || remaining > base.n - boardKnown)
      fail('总雷数与盘面已知雷冲突');
    if (required !== remaining)
      fail('各组还差的雷没有正好用完全盘剩余雷数，不能推出组外全空');

    const endpointConclusions = [];
    for (const group of groups) {
      if (group.need === 0)
        for (const cell of group.cells) endpointConclusions.push({ cell, val: SAFE });
      else if (group.need === group.size)
        for (const cell of group.cells) endpointConclusions.push({ cell, val: MINE });
    }
    const outsideConclusions = outside.map(cell => ({ cell, val: SAFE }));
    const expectedConclusions = sortedConclusions([
      ...endpointConclusions,
      ...outsideConclusions,
    ]);
    if (!sameConclusions(step.conclusions, expectedConclusions))
      fail('x-network 结论含有本定理无法解释的格或取值');
    const expectedAfter = base.initial.slice();
    for (const item of expectedConclusions) expectedAfter[item.cell] = item.val;
    if (!sameState(valuesOf(entry.after), expectedAfter) ||
        !sameState(valuesOf(replay.trace.after), expectedAfter) ||
        expectedAfter[proof.target.cell] !== SAFE)
      fail('重放终点与“各组确定、组外全空”的结论不符');

    return {
      proof,
      trace: replay.trace,
      checked: replay.checked,
      entry,
      initial: base.initial.slice(),
      after: expectedAfter,
      target: proof.target.cell,
      total: base.total,
      boardKnown,
      remaining,
      groups,
      union,
      outside,
      endpointConclusions: sortedConclusions(endpointConclusions),
      outsideConclusions: sortedConclusions(outsideConclusions),
      expectedConclusions,
    };
  }

  function verify(proof, trace) {
    try {
      const info = analyze(proof, trace);
      return { ok: true, errors: [], trace: info.trace, entries: [info.entry] };
    } catch (error) {
      return { ok: false, errors: [String(error?.message || error)] };
    }
  }

  function inspect(proof, trace) {
    try {
      return { ok: true, info: analyze(proof, trace) };
    } catch (error) {
      return { ok: false, error: error?.message || String(error) };
    }
  }

  const GROUPS_PER_CARD = 4;

  function groupToken(api, cells) {
    return cells.length === 1 ? api.cell(cells[0]) : api.group(cells);
  }

  function countSuffix(group) {
    if (group.size === 1)
      return group.need === 0 ? '为空' : '是雷';
    if (group.need === 0) return '全为空';
    if (group.need === group.size) return '全为雷';
    return `恰有 ${group.need} 颗雷`;
  }

  function groupMapText(api, groups) {
    return groups.map(group =>
      `${groupToken(api, group.cells)}${countSuffix(group)}`).join('、');
  }

  function paginateGroups(groups) {
    const pages = [];
    for (let offset = 0; offset < groups.length; offset += GROUPS_PER_CARD)
      pages.push({
        indices: groups.slice(offset, offset + GROUPS_PER_CARD)
          .map((_, index) => offset + index),
        groups: groups.slice(offset, offset + GROUPS_PER_CARD),
      });
    return pages;
  }

  function fixedConclusions(groups) {
    const out = [];
    for (const group of groups) {
      if (group.need === 0)
        for (const cell of group.cells) out.push({ cell, val: SAFE });
      else if (group.need === group.size)
        for (const cell of group.cells) out.push({ cell, val: MINE });
    }
    return sortedConclusions(out);
  }

  function countsCard(info, page, writer, number, before) {
    const card = writer.card({
      number,
      before: before.slice(),
      conclusions: fixedConclusions(page.groups).map(item => ({ ...item })),
      css: 'pcount-card px-cross-disjoint-groups px-cross-disjoint-counts',
      describe(api) {
        const names = page.groups.map(group => groupToken(api, group.cells));
        const lines = [
          '按 [X] 规则，数字只数自身十字线上的雷。每条线索去掉中心格、已知安全格和这条线上的已知雷后，未定格只剩它对应的那一组。',
        ];
        page.groups.forEach((group, index) => {
          const clue = api.clue(group.clue.cell);
          const known = group.knownMines === 0
            ? '线上没有已知雷'
            : `线上已经有 ${group.knownMines} 颗已知雷`;
          lines.push(
            `${clue}的读数是 ${group.clue.value}，${known}，所以${names[index]}${countSuffix(group)}。`
          );
        });
        return {
          title: groupMapText(api, page.groups),
          text: lines,
          figureCaption: '同色格属于同一个未定格组，组内不逐格标字母。数字旁的序号标出本卡用到的线索。',
        };
      },
    });
    card.before = before.slice();
    card.scope = 'root';
    card.role = 'groups-exact';
    card.recordIndices = [0];
    card.groupIndices = page.indices.slice();
    return card;
  }

  function reservedFromCountCards(info, pages, cards) {
    const reserved = [];
    pages.forEach((page, pageIndex) => {
      const source = cards[pageIndex];
      for (const groupIndex of page.indices) {
        const group = info.groups[groupIndex];
        if (group.cells.length === 1) continue;
        const color = source.opts.regionColors.get(group.cells[0]);
        if (!color || group.cells.some(cell => source.opts.regionColors.get(cell) !== color))
          fail(`第 ${pageIndex + 1} 张计数卡的第 ${groupIndex + 1} 组没有统一颜色`);
        reserved.push({ cells: group.cells.slice(), color });
      }
    });
    return reserved;
  }

  function quantityRows(info, pages, counts, api) {
    const rows = [];
    pages.forEach((page, pageIndex) => {
      const sourceNumber = counts[pageIndex].number;
      for (const groupIndex of page.indices) {
        const group = info.groups[groupIndex];
        const clue = api.clue(group.clue.cell);
        const label = pages.length === 1
          ? `${clue}的${groupToken(api, group.cells)}`
          : `第 ${sourceNumber} 张卡·${clue}的组`;
        const marks = group.need === 0
          ? '无'
          : Array.from({ length: group.need }, () => '⚑').join(' ');
        rows.push({
          groupIndex,
          sourceCard: sourceNumber,
          clue: group.clue.cell,
          need: group.need,
          text: `${label}　${marks}`,
        });
      }
    });
    return rows;
  }

  function outsideCard(info, pages, counts, writer, number, before, reserved) {
    let rows = [];
    const card = writer.card({
      number,
      before: before.slice(),
      conclusions: info.outsideConclusions.map(item => ({ ...item })),
      reserved: reserved.map(item => ({ cells: item.cells.slice(), color: item.color })),
      css: 'pcount-card px-cross-disjoint-groups px-cross-disjoint-outside',
      describe(api) {
        const target = api.letter(info.target);
        const outsideArea = info.outside.length > 1 ? api.group(info.outside) : '';
        rows = quantityRows(info, pages, counts, api);
        const title = info.outside.length === 1
          ? `${target}为空`
          : `${outsideArea}全为空`;
        const outsideSentence = info.outside.length === 1
          ? `${target}是组外唯一的未定格，所以${target}为空。`
          : `${target}在${outsideArea}内，所以${target}为空。`;
        const totalSentence = info.remaining === 0
          ? `上面各组没有小旗。全盘共有 ${info.total} 颗雷，盘上已有 ${info.boardKnown} 颗已知雷，已经没有还差的雷，组外不能再有雷。`
          : `上面各组共画了 ${info.remaining} 面小旗。全盘共有 ${info.total} 颗雷，盘上已有 ${info.boardKnown} 颗已知雷；所有未定格合起来还差 ${info.remaining} 颗雷。小旗的总数与还差的雷数相同，所以这些组已用完全部还差的雷，组外不能再有雷。`;
        const figureCaption = info.outside.length === 1
          ? (pages.length === 1
            ? '推导出的雷格和空格用边框标出。多格组沿用前一张卡的颜色，组内不逐格标字母。'
            : '推导出的雷格和空格用边框标出。本卡按源卡号和线索号列出各组要放的雷，组外未定格全部为空。')
          : (pages.length === 1
            ? `推导出的雷格和空格用边框标出。多格组沿用前一张卡的颜色；${outsideArea}的每一格都推出为空。`
            : `推导出的雷格和空格用边框标出。本卡按源卡号和线索号列出各组要放的雷；${outsideArea}的每一格都推出为空。`);
        return {
          title,
          text: [
            '下面逐组列出各组要放的雷。每个 ⚑ 只表示这一组要放一颗雷，不表示雷的位置；行尾为“无”的组不放雷。',
            rows.map(row => row.text).join('<br>'),
            totalSentence,
            outsideSentence,
            api.wiki('x-quota-fill', '各组的雷已够全盘所需，组外格为空'),
          ],
          figureCaption,
        };
      },
    });
    card.before = before.slice();
    card.scope = 'root';
    card.role = 'outside-safe';
    card.recordIndices = [0];
    card.quantityRows = rows.map(({ groupIndex, sourceCard, clue, need }) => ({
      groupIndex, sourceCard, clue, need,
    }));
    return card;
  }

  function plainText(value) {
    return String(value).replace(/<[^>]*>/g, '').replace(/\s+/g, ' ').trim();
  }

  function assertCards(info, pages, cards) {
    if (cards.length !== pages.length + 1)
      fail('每组计数卡之后必须恰好接一张组外全空卡');
    const outside = cards[cards.length - 1];
    const allClues = sorted(info.groups.map(group => group.clue.cell));
    let state = info.initial.slice();
    for (let pageIndex = 0; pageIndex < pages.length; pageIndex++) {
      const page = pages[pageIndex], card = cards[pageIndex];
      const expected = state.slice();
      for (const item of fixedConclusions(page.groups)) expected[item.cell] = item.val;
      if (!sameState(card.before, state) || !sameState(card.after, expected))
        fail(`第 ${pageIndex + 1} 张计数卡的起止状态与所列各组不符`);
      const pageClues = sorted(page.groups.map(group => group.clue.cell));
      if (!same(sorted(card.references.clues), pageClues) ||
          !same(sorted([...card.opts.clueBadges.keys()]), pageClues))
        fail(`第 ${pageIndex + 1} 张计数卡没有恰好标出本页各组的授权线索`);
      const colorOwners = new Map();
      for (const groupIndex of page.indices) {
        const group = info.groups[groupIndex];
        if (group.cells.length > 1) {
          if (!card.references.groups.some(cells => sameCells(cells, group.cells)))
            fail(`第 ${pageIndex + 1} 张计数卡没有整组标出多格组 ${groupIndex + 1}`);
          const colors = new Set(group.cells.map(cell => card.opts.regionColors.get(cell)));
          if (colors.size !== 1 || colors.has(undefined))
            fail(`第 ${pageIndex + 1} 张计数卡的多格组没有统一的颜色区`);
          const color = [...colors][0];
          if (colorOwners.has(color))
            fail(`第 ${pageIndex + 1} 张计数卡把两个不同组画成了同一种颜色`);
          colorOwners.set(color, groupIndex);
          for (const cell of group.cells)
            if (card.opts.letters.has(cell))
              fail('多格组不得逐格添加字母');
        } else if (!card.opts.letters.has(group.cells[0])) {
          fail(`第 ${pageIndex + 1} 张计数卡没有标出单格组 ${groupIndex + 1}`);
        }
      }
      state = expected;
    }
    if (!sameState(outside.before, state) || !sameState(outside.after, info.after))
      fail('组外全空卡的起止状态与前面的组计数结论不符');
    const covered = [...new Set(cards.flatMap(card => card.recordIndices || []))]
      .sort((a, b) => a - b);
    if (!same(covered, [0]))
      fail('全部图卡没有完整覆盖唯一的 x-network 步骤');
    if (!same(sorted(outside.references.clues), allClues) ||
        !same(sorted([...outside.opts.clueBadges.keys()]), allClues))
      fail('组外全空卡没有重述全部授权线索');
    const expectedRows = pages.flatMap(page => page.indices);
    const actualRows = Array.isArray(outside.quantityRows) ? outside.quantityRows : [];
    if (!same(actualRows.map(row => row.groupIndex), expectedRows) ||
        actualRows.some((row, index) => {
          const group = info.groups[expectedRows[index]];
          return row.clue !== group.clue.cell || row.need !== group.need ||
            row.sourceCard !== cards[Math.floor(expectedRows[index] / GROUPS_PER_CARD)].number;
        }))
      fail('组外全空卡的数量表没有按顺序逐组列出全部所需雷数');
    const visibleFlags = (plainText(outside.text).match(/⚑/gu) || []).length;
    // One ⚑ appears in the legend; every remaining occurrence belongs to
    // exactly one group's required count.
    if (visibleFlags !== info.remaining + 1)
      fail('组外全空卡的 ⚑ 没有逐组对应全部还差的雷数');
    if (!outside.text.includes('href="proof-wiki.html#x-quota-fill"') ||
        !outside.text.includes('各组的雷已够全盘所需，组外格为空'))
      fail('组外全空卡缺少总雷数说明的 Wiki 链接');

    const expectedGroupRefs = [];
    if (pages.length === 1)
      for (const group of info.groups)
        if (group.cells.length > 1) expectedGroupRefs.push(sorted(group.cells).join(','));
    if (info.outside.length > 1)
      expectedGroupRefs.push(sorted(info.outside).join(','));
    const actualGroupRefs = outside.references.groups
      .map(cells => sorted(cells).join(',')).sort();
    if (!same(actualGroupRefs, expectedGroupRefs.sort()))
      fail('组外全空卡引用组与单页/分页规则不符');

    const expectedColored = [];
    if (pages.length === 1)
      for (const group of info.groups)
        for (const cell of group.cells)
          if (group.cells.length > 1) expectedColored.push(cell);
    if (info.outside.length > 1) expectedColored.push(...info.outside);
    if (!same(sorted([...outside.opts.regionColors.keys()]), sorted(expectedColored)))
      fail('组外全空卡的染色范围不符');

    if (pages.length === 1) {
      const counts = cards[0];
      for (const group of info.groups) {
        if (group.cells.length > 1) {
          for (const cell of group.cells) {
            if (outside.opts.letters.has(cell))
              fail('多格组不得逐格添加字母');
            if (outside.opts.regionColors.get(cell) !== counts.opts.regionColors.get(cell))
              fail('同一多格组在两张卡上的颜色不一致');
          }
        } else if (!outside.opts.letters.has(group.cells[0])) {
          fail('组外全空卡没有沿用单格组的字母');
        }
      }
    } else if (outside.references.groups.some(cells =>
      info.groups.some(group => sameCells(cells, group.cells)))) {
      fail('分页后的组外全空卡不得用重复颜色重画前面各组');
    }

    if (info.outside.length > 1) {
      const colors = new Set(info.outside.map(cell => outside.opts.regionColors.get(cell)));
      if (colors.size !== 1 || colors.has(undefined))
        fail('多个组外未知格没有统一染色');
      const color = [...colors][0];
      if (pages.length === 1) {
        const sourceColors = new Set(info.groups
          .filter(group => group.cells.length > 1)
          .map(group => outside.opts.regionColors.get(group.cells[0])));
        if (sourceColors.has(color))
          fail('组外区的颜色与前面已有组冲突');
      }
      for (const cell of info.outside)
        if (cell !== info.target && outside.opts.letters.has(cell))
          fail('组外区只能给目标 A 标字母');
      if (!/^[蓝橙紫青粉金靛绿]区全为空$/.test(plainText(outside.title)))
        fail('多个组外未知格时标题必须写该区全为空');
      if (!plainText(outside.text).includes('A在'))
        fail('多个组外未知格时正文没有说明 A 在此区');
    } else if (!same(sorted([...outside.opts.letters.keys()]), [info.target])) {
      fail('单格组外卡只应给目标 A 标字母');
    }
    if (outside.opts.letters.get(info.target) !== 'A')
      fail('目标格没有使用唯一字母 A');
    for (const cell of info.outside)
      if (outside.after[cell] !== SAFE)
        fail('第二张卡没有推出全部组外未定格为空');
    for (const card of cards) {
      const text = plainText(card.title + ' ' + card.text + ' ' + (card.figureCaption || ''));
      if (/undefined|NaN|\u0001|\u0002/.test(text))
        fail('图卡留有未替换标记');
      if (/(假设|反证|分类|枚举|矛盾|名额|容量|联立|份雷|坐标|模型|可行解|机器得出|绿框|A中|A里面)/u.test(text))
        fail('图卡含有不适合读者复述的术语：' + text);
      if (/(?:\(\s*\d+\s*[,，]\s*\d+\s*\)|第\s*\d+\s*[行列])/.test(text))
        fail('图卡不得出现坐标');
      if (/[=+≤≥−×÷]/u.test(text))
        fail('图卡不得要求读者按算式计算');
      if (/[?？]\s*$/.test(plainText(card.title)))
        fail('标题必须写结论');
    }
  }

  function render(proof, suppliedTrace, options = {}) {
    if (!mentionsNetwork(proof)) return null;
    const info = analyze(proof, suppliedTrace);
    const writer = options.writer || View.createProofWriter(proof);
    const start = Number.isInteger(options.number) ? options.number : 1;
    const pages = paginateGroups(info.groups);
    const cards = [];
    let before = info.initial.slice(), number = start;
    for (const page of pages) {
      const card = countsCard(info, page, writer, number++, before);
      before = card.after.slice();
      cards.push(card);
    }
    const reserved = reservedFromCountCards(info, pages, cards);
    const outside = outsideCard(info, pages, cards, writer, number, before, reserved);
    cards.push(outside);
    assertCards(info, pages, cards);
    return {
      writer,
      analysis: info,
      info,
      pages,
      cards,
      items: [{ entry: info.entry, analysis: info, cards }],
      recordIndices: [0],
      html: writer.html(proof, cards, options.assumedCells || []),
      text: writer.text(cards),
    };
  }

  function html(proof, trace, options) {
    const result = render(proof, trace, options);
    return result ? result.html : null;
  }

  function text(proof, trace, options) {
    const result = render(proof, trace, options);
    return result ? result.text : null;
  }

  return Object.freeze({
    VARIANT,
    RULE,
    handles,
    analyze,
    verify,
    inspect,
    render,
    html,
    text,
  });
});
