/*
 * Strict reader and cards for a single-connector safe conclusion.
 *
 * The view independently recomputes the relaxed graph, its known-mine
 * components, and the intersection of the target's G-neighbours with every
 * component's G-boundary. It consumes the complete checked trace and accepts
 * only ordinary clue/total sources, a clearly explained total-minus-clue
 * remainder, and prerequisite clue-unit assignments that directly feed those
 * sources. Every step on the trace must belong to the target dependency chain.
 */
(function (root, factory) {
  if (typeof module === 'object' && module.exports)
    module.exports = factory(
      require('./proof_core.js'),
      require('./proof_certificate.js'),
      require('./proof_conn_reach_group.js'),
      require('./proof_view.js'));
  else
    root.HintProofConnReachGroupView = factory(
      root.HintProofCore,
      root.HintProofCertificate,
      root.HintProofConnReachGroup,
      root.HintProofView);
})(typeof self !== 'undefined' ? self : this, function (Core, Certificate, Reach, View) {
  'use strict';

  const { UNK, SAFE, MINE } = Core;
  const OP = Reach.OPERATOR;
  const fail = text => { throw new Error('单格连接者上界图卡：' + text); };
  const plain = value => !!value && typeof value === 'object' && !Array.isArray(value);
  const empty = value => Array.isArray(value) && value.length === 0;
  const own = (value, key) => Object.prototype.hasOwnProperty.call(value, key);
  const exactKeys = (value, keys) => plain(value) &&
    Object.keys(value).length === keys.length && keys.every(key => own(value, key));
  const sorted = cells => Array.from(cells).sort((a, b) => a - b);
  const sameCells = (a, b) => Array.isArray(a) && Array.isArray(b) &&
    a.length === b.length && a.every((cell, index) => cell === b[index]);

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

  const stable = value => JSON.stringify(normalize(value)) ?? 'undefined';
  const same = (a, b) => stable(a) === stable(b);
  const word = value => value === 1 ? '一' : value === 2 ? '两' : String(value);
  const adjacent = (N, a, b) => Math.max(
    Math.abs(Math.floor(a / N) - Math.floor(b / N)),
    Math.abs(a % N - b % N)) === 1;

  function neighbors(N, cell) {
    const n = N * N, row = Math.floor(cell / N), col = cell % N, out = [];
    for (let dr = -1; dr <= 1; dr++) for (let dc = -1; dc <= 1; dc++) {
      if (!dr && !dc) continue;
      const r = row + dr, c = col + dc;
      if (r < 0 || r >= N || c < 0 || c >= N) continue;
      const next = r * N + c;
      if (next >= 0 && next < n) out.push(next);
    }
    return out.sort((a, b) => a - b);
  }

  function validState(value, n) {
    return Array.isArray(value) && value.length === n &&
      value.every(cell => cell === UNK || cell === SAFE || cell === MINE);
  }

  function normalizeBound(value, n) {
    if (!exactKeys(value, ['cells', 'side', 'value']) ||
        !Array.isArray(value.cells) || !value.cells.length ||
        value.cells.some(cell => !Number.isInteger(cell) || cell < 0 || cell >= n) ||
        value.side !== 'exact' ||
        !Number.isInteger(value.value) || value.value < 0 || value.value > value.cells.length)
      return null;
    const cells = sorted(value.cells);
    return new Set(cells).size === cells.length
      ? { cells, side: 'exact', value: value.value } : null;
  }

  function canonicalRef(value) {
    if (!exactKeys(value, ['kind', 'scope', 'id']) ||
        (value.kind !== 'bound' && value.kind !== 'prop') ||
        value.scope !== 'root' || !Number.isSafeInteger(value.id) || value.id < 1)
      return null;
    return { kind: value.kind, scope: 'root', id: value.id };
  }

  const refKey = ref => `${ref.kind}:${ref.scope}:${ref.id}`;
  const handles = op => op === OP;

  function relaxedComponents(N, open) {
    const seen = new Set(), result = [];
    for (const start of [...open].sort((a, b) => a - b)) {
      if (seen.has(start)) continue;
      const part = [], queue = [start];
      seen.add(start);
      for (let at = 0; at < queue.length; at++) {
        const cell = queue[at];
        part.push(cell);
        for (const next of neighbors(N, cell)) {
          if (!open.has(next) || seen.has(next)) continue;
          seen.add(next);
          queue.push(next);
        }
      }
      result.push(part.sort((a, b) => a - b));
    }
    return result;
  }

  function validateBoard(proof, before) {
    const N = proof?.N;
    if (!Number.isSafeInteger(N) || N < 1 || !Array.isArray(proof.rows) ||
        proof.rows.length !== N || proof.rows.some(row => typeof row !== 'string' || row.length !== N) ||
        !validState(before, N * N))
      fail('缺少盘面或重放前状态');
    for (let cell = 0; cell < before.length; cell++) {
      const ch = proof.rows[Math.floor(cell / N)][cell % N];
      if (ch !== '.' && ch !== 'F' && ch !== '?' && !/^[0-9A-Z]$/.test(ch)) fail('盘面字符无效');
      const known = ch === 'F' ? MINE : ch === '?' || /^[0-9A-Z]$/.test(ch) ? SAFE : null;
      if (known !== null && before[cell] !== known) fail('重放前状态改变了盘面已知事实');
    }
  }

  function analyze(proof, before, fact, target) {
    const N = proof.N;
    const knownInGroup = fact.cells.filter(cell => before[cell] === MINE).length;
    const group = fact.cells.filter(cell => before[cell] === UNK).sort((a, b) => a - b);
    const groupSet = new Set(group);
    const budget = fact.value - knownInGroup;
    const upper = fact.side === 'max' ? Math.min(budget, group.length) : budget;
    const otherAllowance = upper - 1;
    const knownMines = before.flatMap((value, cell) => value === MINE ? [cell] : []);
    const open = new Set(before.flatMap((value, cell) =>
      value === MINE || value === UNK && !groupSet.has(cell) ? [cell] : []));
    const openNeighbors = neighbors(N, target).filter(cell => open.has(cell));
    const blocks = relaxedComponents(N, open)
      .filter(part => part.some(cell => before[cell] === MINE));
    const near = group.filter(cell => cell !== target && adjacent(N, target, cell));
    const touchesAll = new Set(group.filter(cell => cell !== target));
    for (const block of blocks) {
      const touches = new Set();
      for (const cell of group) {
        if (cell === target) continue;
        if (block.some(other => adjacent(N, cell, other))) touches.add(cell);
      }
      for (const cell of [...touchesAll]) if (!touches.has(cell)) touchesAll.delete(cell);
      if (!touchesAll.size) break;
    }
    const commonCells = [...touchesAll].sort((a, b) => a - b);
    const connectors = otherAllowance >= 1
      ? near.filter(cell => touchesAll.has(cell)) : [];
    return {
      group,
      knownInGroup,
      budget,
      upper,
      otherAllowance,
      knownMines,
      open,
      openNeighbors,
      blocks,
      near,
      common: commonCells,
      connectors,
    };
  }

  function proofShape(proof) {
    if (!plain(proof) || proof.version !== 2 || proof.mode !== 'direct')
      fail('只支持通过公共重放的 v2 直接证明');
    if (proof.conn !== true) fail('证明没有启用 [C]');
    for (const key of [
      'outside', 'quad', 'triple', 'multi', 'liar', 'wall', 'cancellation',
      'cross', 'domino', 'p', 'e', 'snake', 'balance',
    ]) {
      if (proof[key] === true) fail('不接受同时启用其他规则：' + key);
    }

    const N = proof.N, n = N * N;
    if (!Number.isInteger(N) || N < 1 || !Core.validRows(N, proof.rows))
      fail('盘面行无效');
    if (proof.rows.some(row => /[^.?F0-8]/.test(row)))
      fail('只支持普通数字线索盘面');
    if (!exactKeys(proof.target, ['cell', 'value']) ||
        !Core.validTarget(proof.target, n) || proof.target.value !== SAFE)
      fail('目标格无效，或目标结论不是为空');

    const initial = Array.from(Core.parseRows(N, proof.rows));
    if (!validState(Array.from(proof.facts || []), n) || !same(proof.facts, initial))
      fail('证明初始事实与盘面不符');
    if (initial[proof.target.cell] !== UNK)
      fail('目标格在盘面中不是未知格');

    const cluesByCell = new Map();
    if (!Array.isArray(proof.clues))
      fail('授权线索列表无效');
    for (const clue of proof.clues) {
      if (!exactKeys(clue, ['cell', 'value']) ||
          !Number.isInteger(clue.cell) || clue.cell < 0 || clue.cell >= n ||
          !Number.isInteger(clue.value) || clue.value < 0 || clue.value > 8 ||
          cluesByCell.has(clue.cell))
        fail('授权线索格式无效或重复');
      const ch = proof.rows[Math.floor(clue.cell / N)][clue.cell % N];
      if (!/^[0-8]$/.test(ch) || Number(ch) !== clue.value || initial[clue.cell] !== SAFE)
        fail('授权线索与盘面数字不符');
      cluesByCell.set(clue.cell, { cell: clue.cell, value: clue.value });
    }

    const total = proof.total == null ? null : proof.total;
    if (total !== null && (!Number.isInteger(total) || total < 0 || total > n))
      fail('证明的总雷数无效');

    const root = proof.root;
    if (!plain(root) || root.scope !== 'root' || root.direct !== true)
      fail('需要根作用域的直接证明');
    if (!empty(root.imports) || !empty(root.assumptions) ||
        root.children !== undefined && !empty(root.children))
      fail('完整轨迹不接受导入、假设或子分支');
    if (!exactKeys(root.finish, ['type']) || root.finish.type !== 'goal')
      fail('证明终点不是目标结论');
    if (!Array.isArray(root.steps) || root.steps.length < 2)
      fail('证明缺少来源计数或末步连接结论');

    return { proof, N, n, initial, cluesByCell, total, root };
  }

  function expectedAfter(initial, target) {
    const after = initial.slice();
    after[target] = SAFE;
    return after;
  }

  function inspectConnector(proof, entry) {
    if (!handles(entry?.step?.op)) return null;
    const before = Array.from(entry.before || []);
    validateBoard(proof, before);
    if (!validState(Array.from(entry.after || []), before.length))
      fail('连接步骤后的状态无效');
    if (!exactKeys(entry.step, ['op', 'premises', 'args', 'kind', 'children', 'claims']) ||
        entry.step.kind !== 'operator' ||
        !plain(entry.step.args) || !same(entry.step.args, {}) ||
        !empty(entry.step.children) ||
        !Array.isArray(entry.step.premises) || entry.step.premises.length !== 1 ||
        !Array.isArray(entry.step.claims) || entry.step.claims.length !== 1 ||
        !Array.isArray(entry.premises) || entry.premises.length !== 1)
      fail('末步不是标准的单格连接步骤');

    const ctx = { ...proof, conn: proof.conn === true };
    const snapshot = { st: before.slice(), facts: [], scope: entry.scope, version: 2 };
    const checked = Reach.check(ctx, snapshot, {
      step: entry.step,
      claims: entry.step.claims,
      premises: entry.premises,
    });
    if (!checked) fail('前提、单格连接交集或逐格结论未通过独立重算');
    if (!same(entry.step.premises, entry.refs) ||
        !same(entry.step.premises[0], entry.premises[0].ref))
      fail('连接步骤没有逐条引用唯一计数前提');
    if (entry.reads !== undefined) {
      const actual = Array.isArray(entry.reads) ? entry.reads.slice().sort((a, b) => a.cell - b.cell) : null;
      if (!actual || !same(actual, checked.reads.slice().sort((a, b) => a.cell - b.cell)))
        fail('连接步骤读取记录与独立重算不一致');
    }
    const fact = entry.premises[0].fact;
    const conclusion = entry.step.claims[0].prop?.body;
    if (!fact || !conclusion || conclusion.val !== SAFE) fail('缺少格组上界或空结论');
    const target = conclusion.cell;
    const after = before.slice();
    after[target] = SAFE;
    if (!same(Array.from(entry.after), after)) fail('重放后状态与目标为空不一致');

    const factEntry = {
      kind: 'prop', id: entry.step.claims[0].id, scope: 'root',
      content: { theory: 'bool', body: { cell: target, val: SAFE } },
    };
    if (!Array.isArray(entry.facts) || entry.facts.length !== 1 ||
        !same(entry.facts[0], factEntry))
      fail('连接步骤没有发表唯一的逐格空结论');

    const analysis = analyze(proof, before, fact, target);
    if (analysis.openNeighbors.length || !analysis.blocks.length ||
        analysis.upper < 1 || analysis.upper > 2 || analysis.connectors.length)
      fail('单格连接交集重算与独立结论不一致');
    return {
      fact,
      target,
      before: before.slice(),
      after,
      conclusions: [conclusion],
      ...analysis,
    };
  }

  function validateTrace(proof, shape, supplied) {
    const checked = Certificate.verifyProof(structuredClone(proof));
    if (!checked.ok) fail('公共完整重放失败：' + (checked.errors || []).join('；'));
    const trace = checked.trace;
    if (!plain(trace) || trace.scope !== 'root' || trace.version !== 2 ||
        trace.status !== 'proved')
      fail('公共重放不是完成的 v2 根直接证明');
    if (!empty(trace.imports) || !empty(trace.assumptions) ||
        trace.children !== undefined && !empty(trace.children))
      fail('公共重放带有导入、假设或子分支');
    if (!exactKeys(trace.finish, ['type']) || trace.finish.type !== 'goal' ||
        !same(trace.target, proof.target))
      fail('公共重放终点或目标不符');
    if (!validState(Array.from(trace.before || []), shape.n) ||
        !validState(Array.from(trace.assumed || []), shape.n) ||
        !validState(Array.from(trace.after || []), shape.n) ||
        !same(trace.before, shape.initial) ||
        !same(trace.assumed, shape.initial))
      fail('公共重放初始或最终状态不符');
    if (!Array.isArray(trace.steps) || trace.steps.length !== shape.root.steps.length)
      fail('公共重放步骤数与证明不符');
    const indices = trace.steps.map(entry => entry?.index);
    if (!same(indices, [...Array(trace.steps.length).keys()]))
      fail('公共重放记录没有按顺序覆盖整条证明');

    if (supplied === undefined) return trace;
    if (Array.isArray(supplied)) {
      if (!same(supplied, trace.steps))
        fail('传入步骤不是公共完整重放的全部步骤');
      return trace;
    }
    if (!plain(supplied) || !same(supplied, trace))
      fail('传入轨迹不是公共完整重放');
    return trace;
  }

  function validateEnvelope(entry, index, previous, shape) {
    if (!plain(entry) || entry.index !== index || entry.scope !== 'root' ||
        entry.version !== 2 || !empty(entry.children) ||
        !same(entry.step, shape.root.steps[index]))
      fail('重放记录的作用域、序号、步骤或分支不一致：第 ' + (index + 1) + ' 步');
    if (!validState(Array.from(entry.before || []), shape.n) ||
        !validState(Array.from(entry.after || []), shape.n) ||
        !same(entry.before, previous))
      fail('重放步骤前后的盘面状态不连续：第 ' + (index + 1) + ' 步');
  }

  function validatePublishedFact(entry, expected, label) {
    if (!Array.isArray(entry.facts) || entry.facts.length !== 1 ||
        !same(entry.facts[0], expected))
      fail(label + '没有准确发表唯一计数事实');
  }

  function assertReads(entry, before, expectedCells, label) {
    const wanted = sorted([...new Set(expectedCells)]);
    if (!Array.isArray(entry.reads) || entry.reads.length !== wanted.length)
      fail(label + '读取记录不完整');
    const seen = new Set();
    for (const read of entry.reads) {
      if (!exactKeys(read, ['cell', 'val']) ||
          !Number.isInteger(read.cell) || read.cell < 0 || read.cell >= before.length ||
          seen.has(read.cell) || read.val !== before[read.cell])
        fail(label + '读取记录含非法、重复或与重放前状态不符的格子');
      seen.add(read.cell);
    }
    if (!same(sorted([...seen]), wanted)) fail(label + '读取了计数之外或遗漏了必要格子');
  }

  function sourceExpected(shape, before, raw, withValue) {
    if (raw?.kind === 'clue') {
      const keys = withValue ? ['kind', 'cell', 'value'] : ['kind', 'cell'];
      if (!exactKeys(raw, keys) || !Number.isInteger(raw.cell) ||
          withValue && !Number.isInteger(raw.value))
        fail('线索来源引用格式无效');
      const clue = shape.cluesByCell.get(raw.cell);
      if (!clue || withValue && raw.value !== clue.value)
        fail('来源引用了证据之外的线索');
      const all = neighbors(shape.N, clue.cell);
      const cells = all.filter(cell => before[cell] === UNK).sort((a, b) => a - b);
      const knownCells = all.filter(cell => before[cell] === MINE);
      const value = clue.value - knownCells.length;
      if (!cells.length || value < 0 || value > cells.length)
        fail('线索周围的未知邻格与剩余雷数不成立');
      return { sourceKind: 'clue', clue, cells, value, knownCells, all };
    }
    if (raw?.kind === 'total') {
      if (!exactKeys(raw, ['kind']) || shape.total === null)
        fail('来源引用了未授权或不存在的总雷数');
      const cells = before.flatMap((value, cell) => value === UNK ? [cell] : []);
      const knownCells = before.flatMap((value, cell) => value === MINE ? [cell] : []);
      const value = shape.total - knownCells.length;
      if (!cells.length || value < 0 || value > cells.length)
        fail('总雷数与当前已知雷、未知格不符');
      return {
        sourceKind: 'total', clue: null, cells, value, knownCells,
        all: cells,
      };
    }
    fail('来源只能是普通线索或总雷数');
  }

  function inspectSource(shape, step, entry, index) {
    const before = Array.from(entry.before);
    if (!same(entry.after, before)) fail('来源计数不能改变盘面格值');
    let style, outputRef, bound, raw, expected;

    if (step.kind === 'bound') {
      style = 'bound';
      if (!exactKeys(step, ['kind', 'id', 'bound', 'rule']) ||
          !Number.isSafeInteger(step.id) || step.id < 1 ||
          !exactKeys(step.rule, ['type', 'from']) || step.rule.type !== 'source' ||
          !Array.isArray(step.rule.from) || step.rule.from.length !== 1)
        fail('来源步骤不是标准的 v2 source bound');
      raw = step.rule.from[0];
      expected = sourceExpected(shape, before, raw, true);
      bound = normalizeBound(step.bound, shape.n);
      if (!bound) fail('source bound 的计数内容无效');
      const wanted = { cells: expected.cells, side: 'exact', value: expected.value };
      if (!same(bound, wanted))
        fail('source bound 与当前线索、总雷数或旗子重算不一致');
      outputRef = { kind: 'bound', scope: 'root', id: step.id };
      validatePublishedFact(entry, {
        kind: 'bound', id: step.id, scope: 'root', content: bound,
      }, '来源计数');
      if (!same(entry.refs, [raw]) || !Array.isArray(entry.premises) ||
          entry.premises.length !== 1 || !same(entry.premises[0].ref, raw) ||
          !same(entry.premises[0].fact, bound))
        fail('来源步骤的引用、前提或事实与独立重算不一致');
      if (expected.sourceKind === 'clue') {
        const source = {
          cells: bound.cells.slice(), side: 'exact', value: bound.value,
          known: expected.knownCells.length,
          clue: { cell: expected.clue.cell, value: expected.clue.value },
          all: expected.all.slice(),
        };
        if (!same(entry.premises[0].source, source))
          fail('source bound 的线索明细与盘面重算不一致');
      }
    } else if (step.kind === 'operator' && step.op === 'count.source') {
      style = 'prop';
      if (!exactKeys(step, ['op', 'premises', 'args', 'kind', 'children', 'claims']) ||
          !plain(step.args) || !same(step.args, {}) || !empty(step.children) ||
          !Array.isArray(step.premises) || step.premises.length !== 1 ||
          !Array.isArray(step.claims) || step.claims.length !== 1)
        fail('count.source 步骤格式无效');
      raw = step.premises[0];
      expected = sourceExpected(shape, before, raw, false);
      const claim = step.claims[0];
      if (!exactKeys(claim, ['id', 'prop']) || !Number.isSafeInteger(claim.id) ||
          claim.id < 1 || !exactKeys(claim.prop, ['theory', 'body']) ||
          claim.prop.theory !== 'count')
        fail('count.source 的计数结论格式无效');
      bound = normalizeBound(claim.prop.body, shape.n);
      const wanted = { cells: expected.cells, side: 'exact', value: expected.value };
      if (!bound || !same(bound, wanted))
        fail('count.source 的计数结论与当前盘面重算不一致');
      outputRef = { kind: 'prop', scope: 'root', id: claim.id };
      validatePublishedFact(entry, {
        kind: 'prop', id: claim.id, scope: 'root',
        content: { theory: 'count', body: bound },
      }, '普通来源计数');
      if (!same(entry.refs, [raw]) || !Array.isArray(entry.premises) ||
          entry.premises.length !== 1 || !same(entry.premises[0].ref, raw) ||
          !same(entry.premises[0].fact, bound))
        fail('count.source 的引用、前提或事实与独立重算不一致');
    } else {
      fail('来源步骤不是真实的普通 source 或 count.source');
    }

    assertReads(entry, before,
      expected.sourceKind === 'clue' ? expected.all : [...Array(shape.n).keys()],
      '来源计数');
    return {
      type: 'source', sourceKind: expected.sourceKind, style, outputRef, bound,
      clue: expected.clue, knownFlags: expected.knownCells,
      all: expected.all, before, after: before.slice(), entry, index, step,
    };
  }

  function inspectRemainder(shape, step, entry, index) {
    const before = Array.from(entry.before);
    if (!same(entry.after, before)) fail('余组计数不能改变盘面格值');
    let style, inputs, inputFacts, outputRef, bound;

    if (step.kind === 'bound') {
      style = 'bound';
      if (!exactKeys(step, ['kind', 'id', 'bound', 'rule']) ||
          !Number.isSafeInteger(step.id) || step.id < 1 ||
          !exactKeys(step.rule, ['type', 'from']) || step.rule.type !== 'remainder' ||
          !Array.isArray(step.rule.from) || step.rule.from.length !== 2)
        fail('余组步骤不是标准的 v2 remainder bound');
      inputs = step.rule.from.map(canonicalRef);
      if (inputs.some(item => !item)) fail('remainder bound 的前提引用无效');
      bound = normalizeBound(step.bound, shape.n);
      if (!bound) fail('remainder bound 的计数内容无效');
      outputRef = { kind: 'bound', scope: 'root', id: step.id };
      validatePublishedFact(entry, {
        kind: 'bound', id: step.id, scope: 'root', content: bound,
      }, '余组计数');
    } else if (step.kind === 'operator' && step.op === 'count.remainder') {
      style = 'prop';
      if (!exactKeys(step, ['op', 'premises', 'args', 'kind', 'children', 'claims']) ||
          !plain(step.args) || !same(step.args, {}) || !empty(step.children) ||
          !Array.isArray(step.premises) || step.premises.length !== 2 ||
          !Array.isArray(step.claims) || step.claims.length !== 1)
        fail('count.remainder 步骤格式无效');
      inputs = step.premises.map(canonicalRef);
      if (inputs.some(item => !item)) fail('count.remainder 的前提引用无效');
      const claim = step.claims[0];
      if (!exactKeys(claim, ['id', 'prop']) || !Number.isSafeInteger(claim.id) ||
          claim.id < 1 || !exactKeys(claim.prop, ['theory', 'body']) ||
          claim.prop.theory !== 'count')
        fail('count.remainder 的计数结论格式无效');
      bound = normalizeBound(claim.prop.body, shape.n);
      if (!bound) fail('count.remainder 的计数内容无效');
      outputRef = { kind: 'prop', scope: 'root', id: claim.id };
      validatePublishedFact(entry, {
        kind: 'prop', id: claim.id, scope: 'root',
        content: { theory: 'count', body: bound },
      }, '余组计数');
    } else {
      fail('步骤不是可清楚解释的余组计数');
    }

    if (!same(entry.refs, inputs) || !Array.isArray(entry.premises) ||
        entry.premises.length !== 2)
      fail('余组步骤没有引用完整的两个来源计数');
    inputFacts = [];
    for (let i = 0; i < 2; i++) {
      if (!same(entry.premises[i].ref, inputs[i]))
        fail('余组步骤的前提引用与顺序不一致');
      const fact = normalizeBound(entry.premises[i].fact, shape.n);
      if (!fact) fail('余组步骤的前提事实无效');
      inputFacts.push(fact);
    }
    assertReads(entry, before, inputFacts.flatMap(fact => fact.cells), '余组计数');
    return {
      type: 'remainder', style, inputRefs: inputs, inputFacts,
      outputRef, bound, before, after: before.slice(), entry, index, step,
    };
  }

  function inspectPreparation(shape, step, entry, index) {
    if (!exactKeys(step, ['kind', 'rule', 'conclusions']) ||
        step.kind !== 'derive' || !exactKeys(step.rule, ['type', 'clue']) ||
        step.rule.type !== 'clue-unit' ||
        !exactKeys(step.rule.clue, ['cell', 'value']))
      fail('前置步骤不是标准的 clue-unit 定格');
    const clue = shape.cluesByCell.get(step.rule.clue.cell);
    if (!clue || clue.value !== step.rule.clue.value)
      fail('前置定格引用了证据之外的线索');
    const before = Array.from(entry.before), after = Array.from(entry.after);
    const all = neighbors(shape.N, clue.cell);
    const cells = all.filter(cell => before[cell] === UNK).sort((a, b) => a - b);
    const knownFlags = all.filter(cell => before[cell] === MINE).sort((a, b) => a - b);
    if (!cells.length || clue.value - knownFlags.length !== cells.length)
      fail('前置线索不能一次推出全部未知邻格为雷');
    if (!Array.isArray(step.conclusions) || step.conclusions.length !== cells.length)
      fail('前置定格的结论数量不符');
    const seen = new Set();
    for (const item of step.conclusions) {
      if (!exactKeys(item, ['cell', 'val']) || item.val !== MINE ||
          !cells.includes(item.cell) || seen.has(item.cell))
        fail('前置定格结论含非法、重复或非雷格');
      seen.add(item.cell);
    }
    if (!same(sorted([...seen]), cells))
      fail('前置定格没有覆盖全部未知邻格');
    const wantedAfter = before.slice();
    for (const cell of cells) wantedAfter[cell] = MINE;
    if (!same(after, wantedAfter))
      fail('前置定格后的状态与重算不符');
    if (!empty(entry.facts) || !empty(entry.refs) || !empty(entry.premises))
      fail('前置定格不应发表计数事实或引用其他前提');
    assertReads(entry, before, all, '前置定格');
    return {
      type: 'preparation', clue, knownFlags, cells,
      before, after, entry, index, step,
    };
  }

  function inspectCountStep(shape, entry, index) {
    const step = entry.step;
    const name = step.op || step.rule?.type;
    if (name === 'clue-unit') return inspectPreparation(shape, step, entry, index);
    if (name === 'source' || name === 'count.source')
      return inspectSource(shape, step, entry, index);
    if (name === 'remainder' || name === 'count.remainder')
      return inspectRemainder(shape, step, entry, index);
    if (handles(step.op)) fail('单格连接步骤必须唯一且位于完整轨迹末尾');
    fail('完整轨迹包含本视图不能解释的步骤：' + (name || step.kind || 'unknown'));
  }

  function countInfoFor(anchor, base, part, shape) {
    const before = Array.from(anchor.before);
    const flags = before.flatMap((value, cell) => value === MINE ? [cell] : []);
    if (!base && !part) {
      if (anchor.sourceKind === 'total') {
        return {
          kind: 'total', creator: anchor, before, outer: anchor.bound,
          flags, totalOnly: true,
        };
      }
      return {
        kind: 'clue', creator: anchor, before, outer: anchor.bound,
        flags, clue: anchor.clue, clueFlags: anchor.knownFlags,
        totalOnly: false,
      };
    }
    return {
      kind: 'remainder', creator: anchor, before, outer: anchor.bound,
      base: base.bound, part: part.bound, flags,
      clue: part.clue, clueFlags: part.knownFlags, totalOnly: false,
    };
  }

  function analyzeTrace(proof, suppliedTrace) {
    const shape = proofShape(proof);
    const trace = validateTrace(proof, shape, suppliedTrace);
    const entries = trace.steps;
    const preparations = [], counts = [];
    let previous = shape.initial.slice();

    for (let index = 0; index < entries.length - 1; index++) {
      const entry = entries[index];
      validateEnvelope(entry, index, previous, shape);
      const parsed = inspectCountStep(shape, entry, index);
      if (parsed.type === 'preparation' && counts.length)
        fail('前置定格必须排在所有计数来源之前');
      if (parsed.type === 'preparation') preparations.push(parsed);
      else counts.push(parsed);
      previous = Array.from(entry.after);
    }

    const last = entries.length - 1;
    const linkEntry = entries[last];
    validateEnvelope(linkEntry, last, previous, shape);
    if (!handles(linkEntry.step.op)) fail('完整轨迹末步不是单格连接结论');
    const link = inspectConnector(proof, linkEntry);
    if (link.target !== proof.target.cell) fail('连接结论没有推出证明目标');
    if (!same(linkEntry.after, expectedAfter(previous, proof.target.cell)))
      fail('完整轨迹最终状态必须只把目标格推出为空');
    if (!same(trace.after, linkEntry.after)) fail('完整轨迹终点与末步结果不一致');

    const used = Certificate.directGoalSteps(trace, proof.target);
    const indices = [...Array(entries.length).keys()];
    if (!same(used.map(entry => entry.index), indices))
      fail('完整轨迹含有未参与目标推导的额外或无用步骤');

    let anchor, base = null, part = null;
    if (counts.length === 1 && counts[0].type === 'source') {
      anchor = counts[0];
    } else if (counts.length === 3 &&
        counts[0].type === 'source' && counts[1].type === 'source' &&
        counts[2].type === 'remainder') {
      anchor = counts[2];
      const remainder = anchor;
      if (!same(remainder.inputRefs, [
        remainder.inputRefs[0], remainder.inputRefs[1],
      ])) fail('余组来源引用格式无效');
      const byRef = new Map(counts.slice(0, 2).map(item => [refKey(item.outputRef), item]));
      base = byRef.get(refKey(remainder.inputRefs[0]));
      part = byRef.get(refKey(remainder.inputRefs[1]));
      if (!base || !part || base === part ||
          base.sourceKind !== 'total' || part.sourceKind !== 'clue')
        fail('余组只能从全盘未知格的来源中扣去一条线索的未知邻格');
      if (!same(remainder.inputFacts[0], base.bound) ||
          !same(remainder.inputFacts[1], part.bound))
        fail('余组前提事实与两个实际来源计数不符');
      if (!same(base.before, remainder.before) || !same(part.before, remainder.before))
        fail('余组来源必须和余组步骤处在同一重放状态');
      if (!part.bound.cells.every(cell => base.bound.cells.includes(cell)))
        fail('余组要扣去的线索未知邻格不在全盘未知格内');
      const partSet = new Set(part.bound.cells);
      const expected = {
        cells: base.bound.cells.filter(cell => !partSet.has(cell)),
        side: 'exact',
        value: base.bound.value - part.bound.value,
      };
      if (!same(remainder.bound, expected))
        fail('余组计数与全盘未知格扣去线索未知邻格的结果不符');
    } else {
      fail('完整轨迹不是本视图可清楚解释的来源、余组或前置计数链');
    }
    if (!same(link.fact, anchor.bound))
      fail('连接步骤没有消费末条计数步骤的准确格组事实');

    const sourceSteps = base ? [base, part] : [anchor];
    for (const preparation of preparations) {
      const needed = sourceSteps.some(sourceStep => {
        if (sourceStep.sourceKind === 'total') return true;
        const support = new Set(neighbors(shape.N, sourceStep.clue.cell));
        return preparation.cells.some(cell => support.has(cell));
      });
      if (!needed) fail('前置定格没有参与任何实际使用的来源计数');
    }

    const count = countInfoFor(anchor, base, part, shape);
    return {
      shape, trace, preparations, counts, count,
      linkEntry, link,
    };
  }

  function countTitle(api, fact) {
    return `${api.group(fact.cells)}${fact.side === 'max' ? '至多有' : '恰有'}${word(fact.value)}颗雷`;
  }

  function clueCountLines(api, info, cells, value) {
    const group = api.group(cells);
    const area = cells.length > 1 ? `${group}这 ${cells.length} 格` : `${group}这一格`;
    const known = info.clueFlags.length;
    const amount = word(value);
    return [
      `${api.clue(info.clue.cell)}的读数是 ${info.clue.value}，` +
        (known
          ? `周围已有 ${known} 颗已确定的雷，所以它的未知邻格还要放${amount}颗雷。`
          : `周围没有已确定的雷，所以它的未知邻格要放${amount}颗雷。`),
      `它的未知邻格只有${area}，所以${group}恰有${amount}颗雷。`,
    ];
  }

  function countText(api, proof, info, target) {
    if (info.kind === 'clue')
      return clueCountLines(api, info, info.outer.cells, info.outer.value);
    const outer = api.group(info.outer.cells);
    const targetName = api.letter(target);
    const amount = word(info.outer.value);
    if (info.kind === 'total') return [
      `盘面共有 ${proof.total} 颗雷，目前已确定 ${info.flags.length} 颗雷。` +
      `全部剩下的未知格正好是${outer}，还要放${amount}颗雷，${targetName}也在这组里，` +
      `所以${outer}恰有${amount}颗雷。`,
    ];
    const inner = api.group(info.part.cells);
    const innerLines = clueCountLines(api, info, info.part.cells, info.part.value);
    return [
      `盘面共有 ${proof.total} 颗雷，目前已确定 ${info.flags.length} 颗雷；` +
      `全部未知格合起来还要放${word(info.base.value)}颗雷，${targetName}也在这里面。`,
      innerLines[0],
      `全部未知格里，除了${inner}以外的格子正好是${outer}，所以${outer}恰有${amount}颗雷。`,
    ];
  }

  function linkDescription(api, info, N) {
    const targetName = api.letter(info.target);
    if (info.openNeighbors.length) fail('目标仍邻接放宽图中的格，不能使用本卡');
    if (info.otherAllowance === 0) {
      const multi = info.group.length > 1;
      const groupName = multi ? api.group(info.group) : null;
      const blockNames = info.blocks.map(block => api.group(block));
      const mineArea = blockNames.join('、');
      const mineSentence = info.blocks.length === 1 && info.blocks[0].length === 1
        ? `已有雷是${mineArea}。`
        : `已有雷在${mineArea}里。`;
      const safeCount = neighbors(N, info.target).length - info.near.length;
      const neighborParts = [];
      if (safeCount) neighborParts.push('已翻开的安全格');
      if (info.near.length) {
        neighborParts.push(multi
          ? `同属${groupName}的另外${word(info.near.length)}格`
          : `同组的另外${word(info.near.length)}格`);
      }
      const neighborText = neighborParts.length
        ? `${targetName}的邻格只有${neighborParts.join('和')}；`
        : `${targetName}没有邻格；`;
      if (!multi) {
        return [
          `[C] 要求所有雷连成一片。${mineSentence}${neighborText}` +
          `${targetName}不挨任何已有雷，接不出雷路，所以${targetName}为空。`,
        ];
      }
      const allUnknownInGroup =
        info.group.length === info.before.filter(value => value === UNK).length;
      if (info.fact.side === 'exact' && allUnknownInGroup) {
        return [
          `[C] 要求所有雷连成一片。${groupName}唯一的一颗雷必须挨着已有雷，才能接入雷区。` +
          `${mineSentence}${neighborText}${targetName}不挨任何已有雷，所以${targetName}为空。`,
        ];
      }
      return [
        `[C] 要求所有雷连成一片。暂时允许${groupName}以外的未知格都能经过，` +
        `让雷路有尽量多的选择。这时包含已知雷的可经过区域有 ${blockNames.length} 片：${blockNames.join('、')}；` +
        `各片中的已知雷都必须接入同一片雷区。` +
        `${targetName}在该格组外没有可通行邻格；该格组中至多能放 ${info.upper} 颗未知雷，` +
        `放不下第二颗同组雷把${targetName}接进雷区；${neighborText}` +
        `${targetName}不挨任何已有雷，所以${targetName}必为空。`,
      ];
    }
    const blockNames = info.blocks.map(block => api.group(block));
    const wiki = api.wiki('c-single-connector', '一格须兼顾全部连接');
    const lines = [
      `[C] 要求所有雷连成一片。暂时允许上一步含${targetName}的格组以外的未知格都能经过，` +
      `让雷路有尽量多的选择。这时包含已知雷的可经过区域有 ${blockNames.length} 片：${blockNames.join('、')}；` +
      `各片中的已知雷都必须接入同一片雷区。`,
    ];
    const nearText = info.near.length
      ? `该格组中与${targetName}相邻的可选格是${api.group(info.near)}。`
      : `${targetName}没有同组邻格。`;
    const commonText = info.common.length
      ? `同时挨着每一片雷区的可选格是${api.group(info.common)}。`
      : '没有一格能同时挨着这些雷区。';
    lines.push(
      `${targetName}在该格组外没有可通行邻格；该格组中至多能放 ${info.upper} 颗未知雷。` +
      `按「${wiki}」，${targetName}要接入全部已知雷，除${targetName}外最多只剩一个同组雷格；` +
      `这一格必须同时挨着${targetName}和上面的每一片区域。`,
      nearText + commonText,
      `两组没有共同格，没有一格能同时接住${targetName}和全部已知雷，所以${targetName}必为空。`);
    return lines;
  }

  function assertDisplayedGroup(card, cells, label) {
    const wanted = sorted(cells);
    if (!wanted.length) return;
    const present = card.references.groups.some(group =>
      group.length === wanted.length &&
      sorted(group).every((cell, index) => cell === wanted[index]));
    if (!present) fail(label + '没有在图卡中显示为完整格组');
    if (wanted.length === 1) {
      if (!card.opts.letters.has(wanted[0]))
        fail(label + '的单格没有字母标记');
    } else if (!wanted.every(cell => card.opts.regionColors.has(cell))) {
      fail(label + '的多格组没有完整区域颜色');
    }
  }

  function assertClueReferences(card, expectedCells, label) {
    const wanted = sorted([...new Set(expectedCells)]);
    if (!same(sorted(card.references.clues), wanted))
      fail(label + '没有准确显示全部来源线索序号');
    for (const cell of wanted)
      if (!card.opts.clueBadges.has(cell))
        fail(label + '缺少线索序号标记');
  }

  function buildConnectorCard(proof, info, number, writer, options = {}) {
    const rendered = writer.card({
      number,
      before: info.before.slice(),
      conclusions: info.conclusions,
      css: 'punified-card pconn-reach-group',
      describe: api => ({
        title: `${api.letter(info.target)}为空`,
        text: linkDescription(api, info, proof.N),
      }),
    });
    if (!rendered.opts.letters.has(info.target)) fail('目标格没有单格字母');
    if (info.otherAllowance === 0 && info.group.length > 1)
      assertDisplayedGroup(rendered, info.group, '目标所在格组');
    for (const block of info.blocks)
      assertDisplayedGroup(rendered, block, '已知雷放宽块');
    const displayed = info.otherAllowance >= 1 ? [info.near, info.common] : [];
    for (const group of displayed)
      assertDisplayedGroup(rendered, group, '交集格组');
    if (!same(rendered.after, info.after)) fail('图卡结论状态与重放不一致');
    rendered.before = info.before.slice();
    rendered.scope = info.entry?.scope || 'root';
    rendered.role = 'step';
    return { analysis: info, card: rendered, writer };
  }

  function countCard(proof, info, number, writer) {
    const rendered = writer.card({
      number,
      before: info.before.slice(),
      conclusions: [],
      css: 'punified-card premainder pconn-reach-count',
      describe: api => ({
        title: countTitle(api, info.outer),
        text: countText(api, proof, info, proof.target.cell),
      }),
    });
    assertClueReferences(rendered,
      info.clue ? [info.clue.cell] : [], '计数卡');
    assertDisplayedGroup(rendered, info.outer.cells, '计数结论格组');
    if (info.kind === 'remainder')
      assertDisplayedGroup(rendered, info.part.cells, '扣去的线索邻格组');
    if (!same(rendered.after, info.before)) fail('纯计数卡不能推进盘面状态');
    rendered.before = info.before.slice();
    rendered.scope = info.creator.entry.scope;
    rendered.role = 'step';
    rendered.countConclusion = structuredClone(info.outer);
    return { analysis: info, card: rendered };
  }

  function preparationCard(proof, preparation, number, writer) {
    const group = preparation.cells;
    const known = preparation.knownFlags.length;
    const rendered = writer.card({
      number,
      before: preparation.before.slice(),
      conclusions: group.map(cell => ({ cell, val: MINE })),
      describe: api => {
        const area = api.group(group);
        const shown = group.length > 1 ? `${area}这 ${group.length} 格` : `${area}这一格`;
        const amount = word(group.length);
        return {
          title: `${area}全是雷`,
          text: `${api.clue(preparation.clue.cell)}的读数是 ${preparation.clue.value}，` +
            (known
              ? `周围已有 ${known} 颗已确定的雷，`
              : '周围没有已确定的雷，') +
            `未知邻格还要放${amount}颗雷。未知邻格只有${shown}，所以这些格全是雷。`,
        };
      },
    });
    assertClueReferences(rendered, [preparation.clue.cell], '前置定格卡');
    assertDisplayedGroup(rendered, group, '前置定格格组');
    if (!same(rendered.after, preparation.after))
      fail('前置图卡状态与重放不符');
    rendered.before = preparation.before.slice();
    rendered.scope = preparation.entry.scope;
    rendered.role = 'step';
    return rendered;
  }

  function inspect(proof, entry) {
    const chain = analyzeTrace(proof);
    if (entry !== undefined && !same(entry, chain.linkEntry))
      fail('待检查步骤不是完整公共轨迹的唯一连接末步');
    return chain.link;
  }

  function card(proof, entry, options = {}) {
    const chain = analyzeTrace(proof);
    if (!entry || !same(entry, chain.linkEntry))
      fail('单步图卡不是完整公共轨迹的唯一连接末步');
    const writer = options.writer || View.createProofWriter(proof);
    const number = Number.isInteger(options.number) ? options.number : 1;
    return buildConnectorCard(proof, chain.link, number, writer, options);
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
    const chain = analyzeTrace(proof, traceOrEntries);
    const writer = options.writer || View.createProofWriter(proof);
    let nextNumber = Number.isInteger(options.number) ? options.number : 1;
    const items = [];

    for (const preparation of chain.preparations) {
      const number = nextNumber++;
      items.push({
        number,
        kind: 'preparation',
        analysis: preparation,
        entry: preparation.entry,
        card: preparationCard(proof, preparation, number, writer),
      });
    }

    const countNumber = nextNumber++;
    const count = countCard(proof, chain.count, countNumber, writer);
    items.push({
      number: countNumber,
      kind: 'count',
      analysis: count.analysis,
      entry: count.analysis.creator.entry,
      card: count.card,
    });

    const connectorNumber = nextNumber++;
    const connector = buildConnectorCard(
      proof, chain.link, connectorNumber, writer, options);
    items.push({
      number: connectorNumber,
      kind: 'connector',
      op: OP,
      analysis: connector.analysis,
      entry: chain.linkEntry,
      card: connector.card,
    });

    for (const item of items) {
      item.html = writer.html(proof, [item.card], options.assumedCells || []);
      item.text = writer.text([item.card]);
    }
    return {
      writer,
      items,
      cards: items.map(item => item.card),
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

  return {
    handles,
    inspect,
    analyze,
    card,
    renderStep,
    renderTrace,
    render,
    html,
    text,
  };
});
