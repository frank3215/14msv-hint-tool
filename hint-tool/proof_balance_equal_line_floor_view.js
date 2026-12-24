/*
 * Reader-facing view for the [B] equal-line floor atom.
 *
 * The view consumes the complete public replay, recomputes the structural
 * relation from the recorded facts, and writes through the common proof
 * writer.  It recognizes arbitrary coordinates, board sizes, and orientations
 * only through the recorded atom; it never matches a fixture id or layout.
 *
 * The atom and checker remain unbounded.  This human diagram deliberately
 * declines very large drawings and returns null so a dedicated presentation
 * can be reviewed later.
 */
(function (root, factory) {
  if (typeof module === 'object' && module.exports)
    module.exports = factory(
      require('./proof_core.js'),
      require('./proof_view.js'),
      require('./proof_balance_equal_line_floor.js')
    );
  else
    root.HintProofBalanceEqualLineFloorView = factory(
      root.HintProofCore,
      root.HintProofView,
      root.HintProofBalanceEqualLineFloor
    );
})(typeof self !== 'undefined' ? self : this, function (Core, View, Floor) {
  'use strict';

  const OP = Floor.OPERATOR;
  const UNK = Core.UNK;
  const SAFE = Core.SAFE;
  const MINE = Core.MINE;
  const SUPPORTED_OPS = new Set([
    'count.source', 'count.sum', 'count.remainder', OP, 'count.fill',
  ]);
  const MIXED = Floor.MIXED_RULES;
  const HUMAN_LIMITS = Object.freeze({
    lines: 4,
    baseDots: 3,
    lower: 16,
  });
  const BANNED = /ceil|平均|算式|若|矛盾|容量|名额|份雷|计数扣减|联立|反证|分类|假设|坐标|undefined|NaN|\u0001|\u0002/i;
  const LINE_COLORS = ['#f97316', '#3b82f6', '#a855f7', '#eab308'];
  const TARGET_LINE_COLOR = '#22c55e';

  const plain = value => !!value && typeof value === 'object' && !Array.isArray(value);
  const fields = (value, keys) => plain(value) &&
    Object.keys(value).every(key => keys.includes(key));
  const exactKeys = (value, keys) => plain(value) &&
    Object.keys(value).length === keys.length &&
    Object.keys(value).every(key => keys.includes(key));
  const empty = value => Array.isArray(value) && value.length === 0;
  const noChildren = value => value === undefined || empty(value);
  const goal = value => fields(value, ['type']) && value.type === 'goal';
  const sorted = cells => cells.slice().sort((a, b) => a - b);
  const sameCells = (a, b) => Array.isArray(a) && Array.isArray(b) &&
    a.length === b.length && a.every((cell, index) => cell === b[index]);
  const stable = value => value === null || typeof value !== 'object'
    ? JSON.stringify(value)
    : Array.isArray(value) ? '[' + value.map(stable).join(',') + ']'
      : '{' + Object.keys(value).sort().map(key =>
        JSON.stringify(key) + ':' + stable(value[key])).join(',') + '}';
  const same = (a, b) => stable(a) === stable(b);
  const stripHtml = value => String(value).replace(/<[^>]*>/g, '');
  const vector = (value, n) => Array.isArray(value) && value.length === n &&
    value.every(item => item === UNK || item === SAFE || item === MINE);
  const normalizeRef = ref => {
    if (!plain(ref)) return null;
    if (ref.kind === 'prop' || ref.kind === 'bound')
      return { kind: ref.kind, scope: ref.scope, id: ref.id };
    if (ref.kind === 'clue')
      return { kind: 'clue', cell: ref.cell, ...(ref.value === undefined ? {} : { value: ref.value }) };
    return null;
  };
  const refKey = ref => {
    const normalized = normalizeRef(ref);
    return normalized && (normalized.kind === 'prop' || normalized.kind === 'bound')
      ? JSON.stringify([normalized.kind, normalized.scope, normalized.id]) : null;
  };
  const factProp = fact => {
    if (fact?.kind === 'prop') return fact.content;
    if (fact?.kind === 'bound')
      return { theory: 'count', body: JSON.parse(JSON.stringify(fact.content || fact.bound)) };
    return null;
  };
  const noArgs = step => plain(step?.args) && Object.keys(step.args).length === 0;
  const refOf = record => ({
    kind: record.ref.kind, scope: record.ref.scope, id: record.ref.id,
  });

  const PROOF_KEYS = [
    'version', 'N', 'rows', 'facts', 'clues', 'target', 'root', 'mode',
    'balance', 'total', ...MIXED, 'coloring', 'reach', 'stats', 'verified',
    'verifyErrors',
  ];
  const TRACE_KEYS = [
    'scope', 'version', 'before', 'assumed', 'after', 'imports',
    'assumptions', 'steps', 'finish', 'status', 'target', 'children',
  ];

  function completeProof(proof) {
    if (!fields(proof, PROOF_KEYS) || proof.version !== 2 || proof.mode !== 'direct' ||
        proof.balance !== true || proof.total != null ||
        MIXED.some(flag => proof[flag] !== undefined && proof[flag] !== false) ||
        proof.coloring !== undefined && proof.coloring !== 'checker' ||
        proof.reach !== undefined || proof.verified === false ||
        proof.verifyErrors !== undefined && !empty(proof.verifyErrors) ||
        !Core.validRows(proof.N, proof.rows, false) ||
        !Core.validTarget(proof.target, proof.N * proof.N)) return false;
    const facts = Array.from(Core.parseRows(proof.N, proof.rows, false));
    return vector(proof.facts, proof.N * proof.N) &&
      same(proof.facts, facts) &&
      proof.facts[proof.target.cell] === UNK &&
      [SAFE, MINE].includes(proof.target.value) &&
      Array.isArray(proof.clues) &&
      proof.clues.every(clue => exactKeys(clue, ['cell', 'value']) &&
        Number.isInteger(clue.cell) && clue.cell >= 0 &&
        clue.cell < proof.N * proof.N && Number.isInteger(clue.value)) &&
      Core.clueEvidenceError(proof.N, proof.rows, facts, proof.clues,
        false, false, false, false, false, {}) === null;
  }

  function readReplay(proof, trace) {
    if (!completeProof(proof) || !fields(trace, TRACE_KEYS)) return null;
    const N = proof.N, n = N * N, root = proof.root;
    if (!fields(root, ['scope', 'direct', 'imports', 'assumptions', 'steps', 'finish']) ||
        root.scope !== 'root' || root.direct !== true ||
        !empty(root.imports) || !empty(root.assumptions) || !goal(root.finish) ||
        !Array.isArray(root.steps) || !root.steps.length ||
        trace.scope !== root.scope || trace.version !== 2 ||
        trace.status !== 'proved' || !empty(trace.imports) ||
        !empty(trace.assumptions) || !noChildren(trace.children) ||
        !goal(trace.finish) || !same(trace.target, proof.target) ||
        !vector(trace.before, n) || !vector(trace.assumed, n) ||
        !vector(trace.after, n) || !same(trace.before, proof.facts) ||
        !same(trace.assumed, trace.before) ||
        !Array.isArray(trace.steps) || trace.steps.length !== root.steps.length)
      return null;

    const scope = root.scope;
    const published = new Map();
    const records = [];
    const entries = [];
    const infoByEntry = new Map();
    const clueByKey = new Map(proof.clues.map(clue =>
      [JSON.stringify([clue.cell, clue.value]), clue]));
    let expected = proof.facts.slice();

    for (let i = 0; i < trace.steps.length; i++) {
      const entry = trace.steps[i], rootStep = root.steps[i], step = entry?.step;
      if (!plain(entry) || !plain(step) || step.kind !== 'operator' ||
          !SUPPORTED_OPS.has(step.op) || !same(step, rootStep) ||
          entry.index !== i || entry.scope !== scope || entry.version !== 2 ||
          !noChildren(entry.children) || !noChildren(step.children) ||
          !Array.isArray(entry.before) || !vector(entry.before, n) ||
          !Array.isArray(entry.after) || !vector(entry.after, n) ||
          !same(entry.before, expected) ||
          !Array.isArray(entry.premises) || !Array.isArray(step.premises) ||
          entry.premises.length !== step.premises.length ||
          !Array.isArray(entry.facts) || !Array.isArray(step.claims) ||
          entry.facts.length !== step.claims.length ||
          !entry.facts.length)
        return null;

      const before = entry.before.slice();
      const resolved = [];
      for (let j = 0; j < entry.premises.length; j++) {
        const item = entry.premises[j];
        const ref = normalizeRef(step.premises[j]);
        const resolvedRef = normalizeRef(item?.ref);
        if (!ref || !resolvedRef || !same(ref, resolvedRef)) return null;
        if (ref.kind === 'clue') {
          const clue = clueByKey.get(JSON.stringify([ref.cell, ref.value]));
          if (!clue) return null;
          resolved.push({ kind: 'clue', clue, ref });
          continue;
        }
        const key = refKey(ref);
        const prior = key && published.get(key);
        if (!prior || !same(ref, prior.ref)) return null;
        if (item.prop !== undefined && !same(item.prop, prior.prop)) return null;
        if (item.fact !== undefined && prior.prop?.theory === 'count' &&
            !same(item.fact, prior.prop.body)) return null;
        resolved.push(prior);
      }

      const own = [];
      for (const claim of step.claims) {
        if (!plain(claim) || !Number.isSafeInteger(claim.id) ||
            !plain(claim.prop) || typeof claim.prop.theory !== 'string') return null;
        const fact = entry.facts.find(candidate =>
          (candidate?.kind || 'prop') === 'prop' &&
          candidate.scope === scope && candidate.id === claim.id);
        if (!fact || !same(fact.content, claim.prop)) return null;
        const key = JSON.stringify(['prop', scope, claim.id]);
        if (published.has(key)) return null;
        const record = {
          ref: { kind: 'prop', scope, id: claim.id },
          key,
          prop: JSON.parse(JSON.stringify(claim.prop)),
          entry,
          index: i,
        };
        published.set(key, record);
        records.push(record);
        own.push(record);
      }
      if (own.length !== entry.facts.length) return null;

      infoByEntry.set(entry, { entry, before, resolved, records: own });
      entries.push(entry);
      expected = entry.after.slice();
    }

    if (!same(expected, trace.after) ||
        expected[proof.target.cell] !== proof.target.value) return null;
    return {
      proof, trace, entries, records, published, infoByEntry,
      N, n, scope, initial: proof.facts.slice(), adj: Core.buildAdj(N),
    };
  }

  function countInfo(record, replay, sides = ['min', 'max', 'exact']) {
    const prop = record?.prop, body = prop?.body;
    if (prop?.theory !== 'count' || !exactKeys(body, ['cells', 'side', 'value']) ||
        !Array.isArray(body.cells) || !body.cells.length ||
        body.cells.length > replay.n ||
        body.cells.some((cell, i) => !Number.isInteger(cell) || cell < 0 ||
          cell >= replay.n || i && body.cells[i - 1] >= cell) ||
        !sides.includes(body.side) || !Number.isInteger(body.value) ||
        body.value < 0 || body.value > body.cells.length) return null;
    return { cells: body.cells.slice(), side: body.side, value: body.value };
  }

  function boolInfo(record, replay) {
    const body = record?.prop?.body;
    if (record?.prop?.theory !== 'bool' ||
        !exactKeys(body, ['cell', 'val']) ||
        !Number.isInteger(body.cell) || body.cell < 0 || body.cell >= replay.n ||
        ![SAFE, MINE].includes(body.val)) return null;
    return { cell: body.cell, val: body.val };
  }

  function directSource(record, proof, replay) {
    const info = replay.infoByEntry.get(record.entry);
    const body = countInfo(record, replay, ['exact']);
    const step = record.entry.step;
    if (!info || !body || step.op !== 'count.source' || !noArgs(step) ||
        info.resolved.length !== 1 || info.resolved[0].kind !== 'clue') return null;
    const clue = info.resolved[0].clue;
    if (info.before[clue.cell] !== SAFE) return null;
    const adj = replay.adj[clue.cell] || [];
    const cells = sorted(adj.filter(cell => info.before[cell] === UNK));
    const flags = adj.filter(cell => info.before[cell] === MINE).length;
    const value = clue.value - flags;
    if (!cells.length || value < 0 || value > cells.length ||
        value !== body.value || !sameCells(cells, body.cells)) return null;
    return {
      kind: 'source',
      record,
      clue,
      cells,
      value,
      leaves: [{ clue, record, cells: cells.slice(), value }],
      records: [record],
    };
  }

  function readExact(record, proof, replay, memo = new Map(), visiting = new Set()) {
    if (!record) return null;
    if (memo.has(record.key)) return memo.get(record.key);
    if (visiting.has(record.key)) return null;
    visiting.add(record.key);
    const body = countInfo(record, replay, ['exact']);
    const info = replay.infoByEntry.get(record.entry);
    const step = record.entry.step;
    let result = null;

    if (body && step.op === 'count.source') {
      result = directSource(record, proof, replay);
    } else if (body && step.op === 'count.sum' && noArgs(step) && info &&
        info.resolved.length >= 2 && info.resolved.every(item => item.entry)) {
      const parts = [];
      let cells = [];
      let value = 0;
      for (const item of info.resolved) {
        const part = readExact(item, proof, replay, memo, visiting);
        if (!part) { parts.length = 0; break; }
        parts.push(part);
        cells.push(...part.cells);
        value += part.value;
      }
      cells.sort((a, b) => a - b);
      if (parts.length >= 2 && new Set(cells).size === cells.length &&
          sameCells(cells, body.cells) && value === body.value) {
        result = {
          kind: 'sum',
          record,
          cells,
          value,
          parts,
          leaves: parts.flatMap(part => part.leaves),
          records: [record, ...parts.flatMap(part => part.records)],
        };
      }
    } else if (body && step.op === 'count.remainder' && noArgs(step) && info &&
        info.resolved.length === 2 && info.resolved.every(item => item.entry)) {
      const whole = readExact(info.resolved[0], proof, replay, memo, visiting);
      const part = readExact(info.resolved[1], proof, replay, memo, visiting);
      if (whole && part && part.value <= whole.value &&
          part.cells.every(cell => whole.cells.includes(cell))) {
        const cells = whole.cells.filter(cell => !part.cells.includes(cell));
        const value = whole.value - part.value;
        if (cells.length && value >= 0 && sameCells(cells, body.cells) &&
            value === body.value) {
          result = {
            kind: 'remainder',
            record,
            whole,
            part,
            cells,
            value,
            leaves: [...whole.leaves, ...part.leaves],
            records: [record, ...whole.records, ...part.records],
          };
        }
      }
    }
    visiting.delete(record.key);
    memo.set(record.key, result);
    return result;
  }

  function lineCells(N, line) {
    return Floor.lineCells(N, line.kind, line.index);
  }

  function readFloor(record, proof, replay, premiseTree) {
    const info = replay.infoByEntry.get(record.entry);
    const step = record.entry.step;
    const claim = countInfo(record, replay, ['min']);
    if (!info || !claim || step.op !== OP || !exactKeys(step.args, ['cover', 'line']) ||
        !Array.isArray(step.args.cover) || step.args.cover.length < 2 ||
        info.resolved.length !== 1 || !premiseTree) return null;

    const published = countInfo(info.resolved[0], replay, ['min', 'exact']);
    if (!published || published.value < 1 ||
        !sameCells(published.cells, premiseTree.cells) ||
        published.value !== premiseTree.value) return null;

    const cover = [];
    for (const raw of step.args.cover) {
      if (!exactKeys(raw, ['kind', 'index']) ||
          !['row', 'column'].includes(raw.kind) ||
          !Number.isInteger(raw.index) || raw.index < 0 || raw.index >= replay.N)
        return null;
      cover.push({
        kind: raw.kind,
        index: raw.index,
        cells: lineCells(replay.N, raw),
      });
    }
    const orientation = cover[0].kind;
    if (cover.some(line => line.kind !== orientation)) return null;
    const indices = cover.map(line => line.index);
    if (new Set(indices).size !== indices.length) return null;
    const dSet = new Set(published.cells);
    if (cover.some(line => !line.cells.some(cell => dSet.has(cell)))) return null;
    const covered = new Set(cover.flatMap(line => line.cells));
    if (!published.cells.every(cell => covered.has(cell))) return null;

    const rawLine = step.args.line;
    if (!exactKeys(rawLine, ['kind', 'index']) ||
        !['row', 'column'].includes(rawLine.kind) ||
        !Number.isInteger(rawLine.index) || rawLine.index < 0 ||
        rawLine.index >= replay.N) return null;
    const outputLine = {
      kind: rawLine.kind,
      index: rawLine.index,
      cells: lineCells(replay.N, rawLine),
    };
    const unknown = sorted(outputLine.cells.filter(cell => info.before[cell] === UNK));
    const flagCells = sorted(outputLine.cells.filter(cell => info.before[cell] === MINE));
    const flags = flagCells.length;
    const floor = Math.ceil(published.value / cover.length);
    const value = floor - flags;
    if (floor < 1 || !unknown.length || value < 1 || value > unknown.length ||
        claim.side !== 'min' || claim.value !== value ||
        !sameCells(claim.cells, unknown)) return null;

    const m = cover.length;
    const base = floor - 1;
    const extra = published.value - m * base;
    if (m > HUMAN_LIMITS.lines || base > HUMAN_LIMITS.baseDots ||
        published.value > HUMAN_LIMITS.lower ||
        extra < 1 || extra > m || m * base + extra !== published.value)
      return null;

    return {
      record,
      premise: info.resolved[0],
      premiseTree,
      cover,
      orientation,
      outputLine,
      cells: published.cells,
      lower: published.value,
      floor,
      base,
      extra,
      claim,
      unknown,
      flagCells,
      flags,
    };
  }

  function ancestors(record, replay) {
    const entries = new Set(), seen = new Set(), stack = [record];
    while (stack.length) {
      const current = stack.pop();
      if (!current?.entry) continue;
      const info = replay.infoByEntry.get(current.entry);
      if (!info) continue;
      entries.add(current.entry);
      for (const item of info.resolved) {
        if (!item?.entry || !item.key || seen.has(item.key)) continue;
        seen.add(item.key);
        stack.push(item);
      }
    }
    return entries;
  }

  function analyze(proof, trace) {
    try {
      const replay = readReplay(proof, trace);
      if (!replay) return null;
      const target = proof.target.cell;
      if (proof.target.value !== MINE) return null;

      const finals = replay.records.filter(record => {
        const body = boolInfo(record, replay);
        return body && body.cell === target && body.val === MINE;
      });
      const anyTarget = replay.records.filter(record => {
        const body = boolInfo(record, replay);
        return body && body.cell === target;
      });
      if (finals.length !== 1 || anyTarget.length !== 1) return null;
      const fillRecord = finals[0];
      const fillInfo = replay.infoByEntry.get(fillRecord.entry);
      if (fillRecord.entry.step.op !== 'count.fill' ||
          !noArgs(fillRecord.entry.step) || !fillInfo ||
          fillInfo.resolved.length !== 1 || !fillInfo.resolved[0].entry) return null;

      const targetCount = fillInfo.resolved[0];
      const targetBody = countInfo(targetCount, replay, ['min', 'exact']);
      const targetInfo = replay.infoByEntry.get(targetCount.entry);
      if (!targetBody || targetBody.side !== 'min' ||
          !sameCells(targetBody.cells, [target]) || targetBody.value !== 1 ||
          targetCount.entry.step.op !== 'count.remainder' ||
          !noArgs(targetCount.entry.step) || !targetInfo ||
          targetInfo.resolved.length !== 2 ||
          !targetInfo.resolved.every(item => item.entry)) return null;

      const floorRecords = replay.records.filter(record =>
        record.entry.step.op === OP);
      if (floorRecords.length !== 1) return null;
      const floorRecord = floorRecords[0];
      const floorInfo = replay.infoByEntry.get(floorRecord.entry);
      if (!floorInfo || floorInfo.resolved.length !== 1 ||
          !floorInfo.resolved[0].entry) return null;

      const premiseTree = readExact(floorInfo.resolved[0], proof, replay);
      if (!premiseTree ||
          !(premiseTree.kind === 'source' || premiseTree.kind === 'sum')) return null;
      const floor = readFloor(floorRecord, proof, replay, premiseTree);
      if (!floor) return null;

      const [whole, partRecord] = targetInfo.resolved;
      if (whole.key !== floorRecord.key ||
          partRecord.entry.step.op !== 'count.remainder' &&
          !['count.source', 'count.sum'].includes(partRecord.entry.step.op))
        return null;
      const partTree = readExact(partRecord, proof, replay);
      if (!partTree || floor.claim.value - partTree.value !== 1 ||
          partTree.cells.some(cell => !floor.claim.cells.includes(cell)))
        return null;
      const remainder = floor.claim.cells.filter(cell => !partTree.cells.includes(cell));
      if (!sameCells(remainder, [target])) return null;

      if (partTree.kind === 'remainder') {
        if (partTree.whole.record.key !== premiseTree.record.key ||
            partTree.part.kind !== 'source') return null;
      } else if (partTree.kind === 'sum') {
        if (!partTree.parts.every(part => part.kind === 'source')) return null;
      } else if (partTree.kind !== 'source') return null;

      const used = new Set();
      for (const record of [
        ...premiseTree.records,
        floorRecord,
        ...partTree.records,
        targetCount,
        fillRecord,
      ]) used.add(record.key);
      if (used.size !== replay.records.length ||
          replay.records.some(record => !used.has(record.key))) return null;

      const neededEntries = ancestors(fillRecord, replay);
      if (neededEntries.size !== replay.entries.length ||
          replay.entries.some(entry => !neededEntries.has(entry))) return null;

      return {
        replay,
        target,
        targetValue: MINE,
        fillRecord,
        targetCount,
        premiseTree,
        floor,
        partTree,
        remainder,
      };
    } catch (_) {
      return null;
    }
  }

  function joinZh(parts) {
    if (parts.length <= 1) return parts[0] || '';
    if (parts.length === 2) return parts[0] + '和' + parts[1];
    return parts.slice(0, -1).join('、') + '和' + parts[parts.length - 1];
  }

  function dotMarkup(color, extra = false) {
    return `<span class="belf-dot" data-extra="${extra ? '1' : '0'}" ` +
      `style="display:inline-block;width:11px;height:11px;border-radius:50%;` +
      `background:${color};box-shadow:0 0 0 1px rgba(15,23,42,.28);"></span>`;
  }

  function equalLineDiagram(floor) {
    const lineWord = floor.orientation === 'row' ? '横行' : '竖列';
    const horizontalLines = floor.orientation === 'row';
    const lineStyle = horizontalLines
      ? 'display:flex;flex-direction:row;gap:5px;align-items:center;' +
        'padding:5px 8px;min-width:34px;min-height:19px;border:1px solid #f59e0b;' +
        'border-radius:999px;background:#fff7ed;box-sizing:border-box;'
      : 'display:flex;flex-direction:column;gap:5px;align-items:center;' +
        'padding:6px 7px;min-width:25px;min-height:38px;border:1px solid #f59e0b;' +
        'border-radius:10px;background:#fff7ed;box-sizing:border-box;';
    const lines = Array.from({ length: floor.cover.length }, () =>
      `<span class="belf-equal-line" style="${lineStyle}">` +
      Array.from({ length: floor.base }, () => dotMarkup('#f97316')).join('') +
      '</span>').join('');
    const extras = Array.from({ length: floor.extra },
      () => dotMarkup('#be123c', true)).join('');
    const extraLabel = `还多出 ${floor.extra} 颗`;
    const aria = `每条${lineWord}先画 ${floor.base} 颗，另有 ${floor.extra} 颗多出的雷`;
    return `<div class="belf-equal-line-diagram" data-orientation="${floor.orientation}" ` +
      `data-cover-lines="${floor.cover.length}" data-base-dots="${floor.base}" ` +
      `data-extra-dots="${floor.extra}" role="img" aria-label="${aria}" ` +
      `style="display:flex;flex-wrap:wrap;align-items:flex-end;gap:8px;max-width:330px;` +
      `margin-top:8px;padding:8px;border:1px solid rgba(148,163,184,.45);border-radius:9px;` +
      `background:rgba(15,23,42,.18)">` +
      `<div class="belf-equal-lines" style="display:flex;` +
      `${horizontalLines ? 'flex-direction:column' : 'flex-direction:row'};gap:6px;align-items:flex-end">` +
      lines + '</div>' +
      '<div class="belf-extra" style="display:flex;flex-direction:column;align-items:center;gap:4px;' +
      'padding:5px 7px;border:1px dashed #fb7185;border-radius:8px;background:rgba(136,19,55,.14)">' +
      `<span style="display:flex;gap:5px;align-items:center">${extras}</span>` +
      `<span style="font-size:11px;line-height:1.2;white-space:nowrap">${extraLabel}</span>` +
      '</div></div>';
  }

  function sourceClues(api, tree) {
    return tree.leaves.map(leaf => api.clue(leaf.clue.cell));
  }

  function premiseDescribe(api, a) {
    const group = api.group(a.premiseTree.cells);
    const clues = sourceClues(api, a.premiseTree);
    const title = `这组格恰有 ${a.premiseTree.value} 颗雷`;
    const text = a.premiseTree.kind === 'source'
      ? `${clues[0]}周围未翻开的${group}恰有 ${a.premiseTree.value} 颗雷。`
      : `${joinZh(clues)}各自看到的格组互不重叠，合起来是${group}，共有 ${a.premiseTree.value} 颗雷。`;
    return { title, text: [text] };
  }

  function floorDescribe(api, a) {
    const f = a.floor;
    const lineWord = f.orientation === 'row' ? '横行' : '竖列';
    const otherWord = f.orientation === 'row' ? '竖列' : '横行';
    const group = api.group(f.cells);
    const intro = `${group}恰有 ${f.lower} 颗雷，全部落在这 ${f.cover.length} 条${lineWord}里。` +
      `按 [B]，每条${lineWord}与每条${otherWord}的雷数相同。`;
    const drawing = f.base
      ? `图中每条${lineWord}先画出 ${f.base} 颗，另画出多出的 ${f.extra} 颗。`
      : `图中画出这 ${f.extra} 颗多出的雷。`;
    const result = `这些${lineWord}必须一样多，所以每条线至少 ${f.floor} 颗雷。` +
      `这就是${api.wiki('b-equal-line-floor', '同雷数的整线不能单独多放雷')}。`;
    return {
      title: `每条线至少 ${f.floor} 颗雷`,
      text: [intro, drawing + '圆点只比较雷数，不指定雷的位置。', result],
      figureCaption: equalLineDiagram(f),
    };
  }

  function partDescribe(api, a) {
    const part = a.partTree;
    const group = api.group(part.cells);
    if (part.kind === 'source') {
      return {
        group,
        text: `${api.clue(part.clue.cell)}看到的${group}恰有 ${part.value} 颗雷。`,
      };
    }
    if (part.kind === 'sum') {
      return {
        group,
        text: `${joinZh(sourceClues(api, part))}各自看到的格组互不重叠，` +
          `合起来是${group}，共有 ${part.value} 颗雷。`,
      };
    }
    if (part.kind === 'remainder') {
      const smaller = api.group(part.part.cells);
      return {
        group,
        text: `${api.clue(part.part.clue.cell)}看到的${smaller}恰有 ${part.part.value} 颗雷，` +
          `并且${smaller}包含在前面那组格中。前面那组格恰有 ${part.whole.value} 颗雷，` +
          `因此余下的${group}恰有 ${part.value} 颗雷。`,
      };
    }
    return null;
  }

  function finalDescribe(api, a) {
    const A = api.letter(a.target);
    const part = partDescribe(api, a);
    if (!part) return null;
    const f = a.floor;
    const lineWord = f.outputLine.kind === 'row' ? '横行' : '竖列';
    const remaining = f.claim.value - a.partTree.value;
    const flags = f.flagCells.map(cell => api.cell(cell)).join('、');
    const flagText = f.flags
      ? `这条${lineWord}已有 ${f.flags} 面旗（${flags}），都是已知雷。`
      : `这条${lineWord}还没有插旗。`;
    return {
      title: `${A}是雷`,
      text: [
        `前一步说明含${A}的${lineWord}至少 ${f.floor} 颗雷。` +
          flagText +
          `因此未知格至少还要放 ${f.claim.value} 颗雷。`,
        `${part.text}这条${lineWord}未翻开的格只有${A}和${part.group}；` +
          `所以余下的 ${remaining} 颗雷只能在${A}，因此${A}是雷。`,
      ],
    };
  }

  function setBoardLines(card, a) {
    const f = a.floor;
    const lines = f.cover.map((line, index) => ({
      kind: line.kind === 'row' ? 'row' : 'col',
      index: line.index,
      color: LINE_COLORS[index % LINE_COLORS.length],
      label: '覆盖线' + (index + 1),
    }));
    lines.push({
      kind: f.outputLine.kind === 'row' ? 'row' : 'col',
      index: f.outputLine.index,
      color: TARGET_LINE_COLOR,
      label: '含目标的整线',
    });
    card.opts.boardLines = lines;
    card.references.boardLines = lines.map(line => ({ ...line }));
  }

  function cardProof(card, atoms, records, references = []) {
    card.scope = 'root';
    card.role = 'derive';
    card.proof = {
      number: card.number,
      scope: 'root',
      role: 'derive',
      atoms: atoms.slice(),
      conclusions: records.map(refOf),
      premises: [...new Map(records.flatMap(record =>
        (record.entry.premises || []).map(item => {
          const ref = normalizeRef(item?.ref);
          return [stable(ref), ref];
        }).filter(([key]) => key)
      )).values()],
      cardReferences: references.slice(),
    };
    return card;
  }

  function render(proof, trace, options = {}) {
    const a = analyze(proof, trace);
    if (!a) return null;
    try {
      const writer = options.writer || View.createProofWriter(proof);
      const premiseRecords = a.premiseTree.records
        .slice().sort((x, y) => x.index - y.index);
      const card1 = writer.card({
        number: 1,
        before: a.premiseTree.record.entry.before,
        conclusions: [],
        reserved: [{ cells: a.premiseTree.cells, color: 'blue' }],
        describe: api => premiseDescribe(api, a),
      });
      cardProof(card1, premiseRecords.map(record => record.entry.step.op),
        premiseRecords);

      const card2 = writer.card({
        number: 2,
        before: a.floor.record.entry.before,
        conclusions: [],
        reserved: [{ cells: a.floor.cells, color: 'blue' }],
        describe: api => floorDescribe(api, a),
      });
      setBoardLines(card2, a);
      cardProof(card2, [OP], [a.floor.record], [1]);

      const partRecords = a.partTree.records.slice()
        .sort((x, y) => x.index - y.index);
      const reserved = [];
      if (a.partTree.kind === 'remainder')
        reserved.push({ cells: a.partTree.part.cells, color: 'orange' });
      reserved.push({ cells: a.partTree.cells, color: 'violet' });
      const card3 = writer.card({
        number: 3,
        before: a.fillRecord.entry.before,
        conclusions: [{ cell: a.target, val: MINE }],
        reserved,
        describe: api => finalDescribe(api, a) || (() => {
          throw new Error('Unsupported final presentation');
        })(),
      });
      cardProof(card3, [
        ...partRecords.map(record => record.entry.step.op),
        'count.remainder', 'count.fill',
      ], [...partRecords, a.targetCount, a.fillRecord], [2]);

      const cards = [card1, card2, card3];
      const expectedAfter = [
        a.premiseTree.record.entry.after,
        a.floor.record.entry.after,
        a.fillRecord.entry.after,
      ];
      for (let i = 0; i < cards.length; i++) {
        if (!same(cards[i].after, expectedAfter[i])) return null;
        const body = stripHtml(cards[i].title) + stripHtml(cards[i].text);
        if (BANNED.test(body) || /[?？]\s*$/.test(stripHtml(cards[i].title))) return null;
        if (i < 2 && cards[i].after[a.target] !== UNK) return null;
        for (const group of cards[i].references.groups) {
          if (group.length < 2) continue;
          if (!group.every(cell => cards[i].opts.regionColors.has(cell) ||
              cards[i].references.singles.includes(cell))) return null;
        }
        for (const clue of cards[i].references.clues)
          if (!cards[i].opts.clueBadges.has(clue)) return null;
      }
      if (cards[1].title !== `每条线至少 ${a.floor.floor} 颗雷` ||
          !cards[1].text.includes(`所以每条线至少 ${a.floor.floor} 颗雷。`) ||
          cards[1].opts.boardLines.length !== a.floor.cover.length + 1 ||
          !cards[1].figureCaption ||
          !cards[2].opts.letters.has(a.target) ||
          cards[2].opts.letters.get(a.target) !== 'A') return null;
      const finalText = stripHtml(cards[2].text);
      const lineWord = a.floor.outputLine.kind === 'row' ? '横行' : '竖列';
      const flagText = a.floor.flags
        ? `这条${lineWord}已有 ${a.floor.flags} 面旗`
        : `这条${lineWord}还没有插旗`;
      const remaining = a.floor.claim.value - a.partTree.value;
      if (!finalText.includes(`至少 ${a.floor.floor} 颗雷`) ||
          !finalText.includes(flagText) ||
          !finalText.includes(`未知格至少还要放 ${a.floor.claim.value} 颗雷`) ||
          !finalText.includes(`余下的 ${remaining} 颗雷只能在`) ||
          a.floor.flagCells.some(cell =>
            !cards[2].opts.letters.has(cell) ||
            cards[2].opts.letters.get(cell) === 'A')) return null;

      const html = writer.html(proof, cards, options.assumedCells || []);
      const text = writer.text(cards);
      if (BANNED.test(stripHtml(text))) return null;
      return { analysis: a, writer, cards, html, text };
    } catch (_) {
      return null;
    }
  }

  return Object.freeze({
    OP,
    HUMAN_LIMITS,
    readReplay,
    analyze,
    render,
    html: (proof, trace, options) => render(proof, trace, options)?.html || null,
    text: (proof, trace, options) => render(proof, trace, options)?.text || null,
  });
});
