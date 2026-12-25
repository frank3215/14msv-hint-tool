/*
 * Strict reader and native cards for the four [P] segment-group atoms and the
 * supported derived-count chains (source/remainder prefix, one segment-group
 * allocation, one empty/fill consumer, and count-fill suffix).
 *
 * The view always obtains a complete v2 direct trace from
 * Certificate.verifyProof, compares it with the supplied full trace, rejects
 * any unused or unsupported step, and independently rechecks every declared
 * premise, read, published fact and after-state against the frozen P module.
 * It writes each supported chain through the common ProofWriter, with one
 * card per step for derived-count chains and the existing merged cards for
 * the legacy [P]-source chains.
 */
(function (root, factory) {
  if (typeof module === 'object' && module.exports)
    module.exports = factory(
      require('./proof_core.js'),
      require('./proof_certificate.js'),
      require('./proof_view.js'),
      require('./proof_p_segment_groups.js')
    );
  else
    root.HintProofPSegmentGroupsView = factory(
      root.HintProofCore,
      root.HintProofCertificate,
      root.HintProofView,
      root.HintProofPSegmentGroups
    );
})(typeof self !== 'undefined' ? self : this,
function (Core, Certificate, View, P) {
  'use strict';

  const { UNK, SAFE, MINE } = Core;
  const OPS = Object.freeze([
    P.OP_MINE_SOURCE, P.OP_SEGMENTS, P.OP_EMPTY, P.OP_FILL,
  ]);
  const SUPPORTED = new Set(OPS);
  const SEGMENT_COLORS = Object.freeze([
    'blue', 'orange', 'violet', 'mint', 'rose', 'gold', 'indigo', 'lime',
  ]);
  const PART_COLORS = Object.freeze([
    'mint', 'violet', 'rose', 'gold', 'indigo', 'lime', 'blue', 'orange',
  ]);
  const BANNED = /段分配|预算|名额|容量|坐标|算式|计数扣减|联立|反证|分类|假设|矛盾|undefined|NaN|\u0001|\u0002/iu;
  const CN = Object.freeze(['零', '一', '两', '三', '四']);
  const sideText = side => side === 'min' ? '至少有' : side === 'max' ? '至多有' : '恰有';
  const lower = body => body.side === 'min' || body.side === 'exact';
  const upper = body => body.side === 'max' || body.side === 'exact';
  const equal = body => body.side === 'exact';
  const own = (value, key) => Object.prototype.hasOwnProperty.call(value, key);
  const plain = value => !!value && typeof value === 'object' &&
    !Array.isArray(value) && !ArrayBuffer.isView(value) &&
    (Object.getPrototypeOf(value) === Object.prototype ||
      Object.getPrototypeOf(value) === null);
  const fields = (value, keys) => plain(value) &&
    Object.keys(value).every(key => keys.includes(key));
  const exactKeys = (value, keys) => plain(value) &&
    Object.keys(value).length === keys.length && keys.every(key => own(value, key));
  const empty = value => Array.isArray(value) && value.length === 0;
  const noChildren = value => value === undefined || empty(value);
  const clone = value => structuredClone(value);
  const stripHtml = value => String(value == null ? '' : value)
    .replace(/<[^>]*>/g, '');
  const word = value => CN[value] || String(value);
  const vector = (value, n) => (Array.isArray(value) || ArrayBuffer.isView(value)) &&
    value.length === n && Array.from(value).every(item =>
      item === UNK || item === SAFE || item === MINE);
  const sameState = (a, b) => vector(a, Array.from(a || []).length) &&
    vector(b, Array.from(b || []).length) &&
    Array.from(a).length === Array.from(b).length &&
    Array.from(a).every((value, index) => value === Array.from(b)[index]);
  const sameCells = (a, b) => Array.isArray(a) && Array.isArray(b) &&
    a.length === b.length && a.every((cell, index) => cell === b[index]);
  const sameCellSet = (a, b) => Array.isArray(a) && Array.isArray(b) &&
    a.length === b.length && new Set(a).size === a.length &&
    a.every(cell => b.includes(cell));

  function basisCardColor(segment, body) {
    if (sameCellSet(body.cells, segment.cells)) return segment.color;
    return SEGMENT_COLORS.find(color =>
      color !== segment.color && color !== 'blue') || 'violet';
  }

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
      if (!Array.isArray(a) || !Array.isArray(b) || a.length !== b.length)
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
    if (!plain(a) || !plain(b) ||
        Object.getPrototypeOf(a) !== Object.getPrototypeOf(b)) return false;
    return sameOwnFields(a, b);
  }
  const fail = () => { throw new Error('P segment-group view rejected'); };
  const handles = op => SUPPORTED.has(op);

  function normalizeRef(ref) {
    if (!exactKeys(ref, ['kind', 'scope', 'id']) ||
        !['prop', 'bound'].includes(ref.kind) || ref.scope !== 'root' ||
        !Number.isSafeInteger(ref.id) || ref.id < 1) return null;
    return { kind: ref.kind, scope: 'root', id: ref.id };
  }

  const refKey = ref => {
    const normalized = normalizeRef(ref);
    return normalized ? JSON.stringify([
      normalized.kind, normalized.scope, normalized.id,
    ]) : null;
  };

  function normalizeReads(value, n) {
    if (!Array.isArray(value)) return null;
    const reads = [];
    for (const item of value) {
      if (!exactKeys(item, ['cell', 'val']) ||
          !Number.isSafeInteger(item.cell) ||
          (n !== undefined && (item.cell < 0 || item.cell >= n)) ||
          ![UNK, SAFE, MINE].includes(item.val)) return null;
      reads.push({ cell: item.cell, val: item.val });
    }
    reads.sort((a, b) => a.cell - b.cell || a.val - b.val);
    if (new Set(reads.map(item => item.cell)).size !== reads.length) return null;
    return reads;
  }

  function normalizeCountBody(value, n) {
    if (!exactKeys(value, ['cells', 'side', 'value']) ||
        !Array.isArray(value.cells) || !value.cells.length ||
        value.cells.some((cell, index) => !Number.isSafeInteger(cell) ||
          cell < 0 || cell >= n || (index > 0 && value.cells[index - 1] >= cell)) ||
        !['min', 'max', 'exact'].includes(value.side) ||
        !Number.isSafeInteger(value.value) || value.value < 0 ||
        value.value > value.cells.length) return null;
    return { cells: value.cells.slice(), side: value.side, value: value.value };
  }

  function readsForCells(cells, before) {
    return [...new Set(cells)].sort((a, b) => a - b)
      .map(cell => ({ cell, val: before[cell] }));
  }

  const COMPETING_FLAGS = Object.freeze([
    'multi', 'liar', 'wall', 'cancellation', 'cross', 'conn', 'outside',
    'quad', 'triple', 'domino', 'snake', 'balance', 'e',
  ]);

  function completeProof(proof) {
    if (!plain(proof) || proof.version !== 2 || proof.mode !== 'direct' ||
        proof.p !== true ||
        (proof.total != null && (!Number.isSafeInteger(proof.total) ||
          proof.total < 0 || proof.total > proof.N * proof.N)) ||
        COMPETING_FLAGS.some(flag => proof[flag] === true) ||
        proof.coloring !== undefined ||
        !Core.validRows(proof.N, proof.rows) ||
        !Core.validTarget(proof.target, proof.N * proof.N))
      return false;
    const initial = Array.from(Core.parseRows(proof.N, proof.rows));
    if (!vector(proof.facts, proof.N * proof.N) ||
        !sameState(proof.facts, initial) ||
        initial[proof.target.cell] !== UNK)
      return false;
    if (!Array.isArray(proof.clues) || !proof.clues.length) return false;
    const clues = [];
    for (const clue of proof.clues) {
      if (!exactKeys(clue, ['cell', 'value']) ||
          !Number.isSafeInteger(clue.cell) || !Number.isSafeInteger(clue.value))
        return false;
      clues.push({ cell: clue.cell, value: clue.value });
    }
    return Core.clueEvidenceError(proof.N, proof.rows, initial, clues,
      false, false, false, false, false, { p: true }) === null;
  }

  function fullTraceShape(proof, trace) {
    if (!plain(trace) ||
        !fields(trace, [
          'scope', 'version', 'before', 'assumed', 'after', 'imports',
          'assumptions', 'steps', 'finish', 'status', 'target', 'children',
        ]))
      return false;
    const n = proof.N * proof.N, root = proof.root, initial = Array.from(proof.facts);
    if (!plain(root) ||
        !fields(root, ['scope', 'direct', 'imports', 'assumptions', 'steps', 'finish']) ||
        root.scope !== 'root' || root.direct !== true ||
        !empty(root.imports) || !empty(root.assumptions) ||
        !plain(root.finish) || root.finish.type !== 'goal' ||
        !Array.isArray(root.steps) || !root.steps.length)
      return false;
    if (trace.scope !== 'root' || trace.version !== 2 ||
        trace.status !== 'proved' || !empty(trace.imports) ||
        !empty(trace.assumptions) || !noChildren(trace.children) ||
        !plain(trace.finish) || trace.finish.type !== 'goal' ||
        !same(trace.target, proof.target) ||
        !vector(trace.before, n) || !vector(trace.assumed, n) ||
        !vector(trace.after, n) ||
        !sameState(trace.before, initial) ||
        !sameState(trace.assumed, initial) ||
        !Array.isArray(trace.steps) ||
        trace.steps.length !== root.steps.length)
      return false;
    return true;
  }

  function replaySnapshotFacts(published) {
    return Array.from(published.values()).map(record => ({
      kind: record.ref.kind, scope: 'root', id: record.ref.id,
      content: clone(record.ref.kind === 'bound' ? record.prop.body : record.prop),
    }));
  }

  function resolvePublishedCountRef(ref, item, before, published, n) {
    const normalized = normalizeRef(ref);
    if (!normalized || !plain(item) || !exactKeys(item, ['ref', 'fact']) ||
        !same(item.ref, ref)) fail();
    const record = published.get(refKey(normalized));
    if (!record || record.prop?.theory !== 'count') fail();
    const body = normalizeCountBody(record.prop.body, n);
    if (!body || !same(record.prop.body, body) || !same(item.fact, body)) fail();
    return { ref: normalized, kind: normalized.kind, body: clone(body), record };
  }

  function resolveSourceRef(ref, item, before, proof, n) {
    if (!plain(item) || !exactKeys(item, ['ref', 'fact']) ||
        !same(item.ref, ref)) fail();
    if (exactKeys(ref, ['kind']) && ref.kind === 'total') {
      if (!Number.isSafeInteger(proof.total) || proof.total < 0) fail();
      const cells = before.flatMap((value, cell) => value === UNK ? [cell] : []);
      const value = proof.total - before.filter(v => v === MINE).length;
      if (!cells.length || value < 0 || value > cells.length) fail();
      const body = { cells, side: 'exact', value };
      if (!same(item.fact, body)) fail();
      return { ref: clone(ref), kind: 'total', body, record: null };
    }
    if (exactKeys(ref, ['kind', 'cells']) && ref.kind === 'capacity') {
      const cells = ref.cells;
      if (!Array.isArray(cells) || !cells.length ||
          cells.some((cell, index) => !Number.isSafeInteger(cell) ||
            cell < 0 || cell >= n || (index > 0 && cells[index - 1] >= cell)) ||
          cells.some(cell => before[cell] !== UNK)) fail();
      const body = { cells: cells.slice(), side: 'max', value: cells.length };
      if (!same(item.fact, body)) fail();
      return { ref: clone(ref), kind: 'capacity', body, record: null };
    }
    fail();
  }

  function inspectBoundStep(entry, step, before, published, proof, index, n, nextBoundId) {
    if (!plain(step) || !exactKeys(step, ['kind', 'id', 'bound', 'rule']) ||
        step.kind !== 'bound') fail();
    const rule = step.rule;
    if (!plain(rule) || !exactKeys(rule, ['type', 'from']) ||
        !['source', 'remainder'].includes(rule.type) ||
        !Array.isArray(rule.from) || !rule.from.length) fail();
    if (entry.provider !== 'count' || entry.variant !== rule.type ||
        entry.trust !== 'atomic' || !noChildren(step.children)) fail();
    if (!Number.isSafeInteger(step.id) || step.id !== nextBoundId) fail();
    if (!Array.isArray(entry.premises) || !Array.isArray(entry.refs) ||
        entry.premises.length !== rule.from.length ||
        entry.refs.length !== rule.from.length ||
        !Array.isArray(entry.facts) || entry.facts.length !== 1 ||
        !Array.isArray(entry.reads)) fail();
    const bound = normalizeCountBody(step.bound, n);
    if (!bound || !same(step.bound, bound)) fail();
    const expectedFact = {
      kind: 'bound', id: step.id, scope: 'root', content: clone(bound),
    };
    if (!same(entry.facts[0], expectedFact) ||
        !sameState(entry.before, before) ||
        !sameState(entry.after, before)) fail();
    for (let j = 0; j < rule.from.length; j++)
      if (!same(entry.refs[j], rule.from[j])) fail();
    const record = {
      ref: { kind: 'bound', scope: 'root', id: step.id },
      key: refKey({ kind: 'bound', scope: 'root', id: step.id }),
      kind: 'bound', prop: { theory: 'count', body: clone(bound) },
      fact: clone(bound), body: clone(bound), entry, index,
      recordType: 'bound', ruleType: rule.type,
    };
    if (rule.type === 'source') {
      if (rule.from.length !== 1) fail();
      const ref = rule.from[0];
      const source = resolveSourceRef(ref, entry.premises[0], before, proof, n);
      if (!same(source.body, bound)) fail();
      const readCells = ref.kind === 'total'
        ? Array.from({ length: n }, (_, cell) => cell)
        : source.body.cells;
      if (!same(normalizeReads(entry.reads, n),
        readsForCells(readCells, before))) fail();
      return {
        kind: 'bound', ruleType: 'source', bound: clone(bound),
        source, base: null, parts: [], resolved: [source],
        records: [record], refs: rule.from.map(ref => clone(ref)),
        before: before.slice(), after: before.slice(), reads: entry.reads,
        entry, index,
      };
    }
    if (rule.from.length < 2) fail();
    const baseRef = rule.from[0];
    const baseNorm = normalizeRef(baseRef);
    if (!baseNorm) fail();
    const base = resolvePublishedCountRef(
      baseRef, entry.premises[0], before, published, n);
    if (!same(base.ref, baseNorm)) fail();
    const parts = [];
    for (let j = 1; j < rule.from.length; j++) {
      const ref = rule.from[j];
      if (!plain(ref)) fail();
      if (exactKeys(ref, ['kind', 'cells']) && ref.kind === 'capacity') {
        const item = entry.premises[j];
        if (!plain(item) || !exactKeys(item, ['ref', 'fact']) ||
            !same(item.ref, ref)) fail();
        const cells = ref.cells;
        if (!Array.isArray(cells) || !cells.length ||
            cells.some((cell, index) => !Number.isSafeInteger(cell) ||
              cell < 0 || cell >= n || (index > 0 && cells[index - 1] >= cell)) ||
            cells.some(cell => before[cell] !== UNK)) fail();
        const body = { cells: cells.slice(), side: 'max', value: cells.length };
        if (!same(item.fact, body)) fail();
        parts.push({
          ref: clone(ref), kind: 'capacity', body, record: null,
        });
      } else {
        parts.push(resolvePublishedCountRef(
          ref, entry.premises[j], before, published, n));
      }
    }
    if (bound.side === 'min' ? !lower(base.body) :
        bound.side === 'max' ? !upper(base.body) : !equal(base.body)) fail();
    for (const part of parts)
      if (bound.side === 'min' ? !upper(part.body) :
          bound.side === 'max' ? !lower(part.body) : !equal(part.body)) fail();
    const used = new Set();
    for (const part of parts)
      for (const cell of part.body.cells) {
        if (used.has(cell)) fail();
        used.add(cell);
      }
    const resultSet = new Set(bound.cells);
    for (const cell of resultSet) if (used.has(cell)) fail();
    const baseSet = new Set(base.body.cells);
    const union = new Set([...used, ...resultSet]);
    const subset = (left, right) => [...left].every(cell => right.has(cell));
    if (!subset(union, baseSet) || !subset(baseSet, union) ||
        union.size !== baseSet.size || !subset(resultSet, baseSet)) fail();
    const sum = parts.reduce((total, part) => total + part.body.value, 0);
    if (bound.value !== base.body.value - sum) fail();
    const factCells = [
      base.body.cells, ...parts.map(part => part.body.cells),
    ].flat();
    if (!same(normalizeReads(entry.reads, n),
      readsForCells(factCells, before))) fail();
    return {
      kind: 'bound', ruleType: 'remainder', bound: clone(bound),
      source: null, base, parts, resolved: [base, ...parts],
      records: [record], refs: rule.from.map(ref => clone(ref)),
      before: before.slice(), after: before.slice(), reads: entry.reads,
      entry, index,
    };
  }

  function inspectDeriveFillStep(entry, step, before, published, index, n) {
    if (!plain(step) || !exactKeys(step, ['kind', 'rule', 'conclusions']) ||
        step.kind !== 'derive') fail();
    const rule = step.rule;
    if (!plain(rule) || !exactKeys(rule, ['type', 'from']) ||
        rule.type !== 'count-fill') fail();
    if (entry.provider !== 'count' || entry.variant !== 'count-fill' ||
        entry.trust !== 'atomic' || !noChildren(step.children)) fail();
    if (!Array.isArray(entry.facts) || entry.facts.length ||
        !Array.isArray(entry.premises) || entry.premises.length !== 1 ||
        !Array.isArray(entry.refs) || entry.refs.length !== 1 ||
        !Array.isArray(entry.reads)) fail();
    const rawFrom = Array.isArray(rule.from)
      ? (rule.from.length === 1 ? rule.from[0] : null) : rule.from;
    const fromRef = normalizeRef(rawFrom);
    if (!fromRef || !same(entry.refs[0], rawFrom)) fail();
    const item = entry.premises[0];
    if (!plain(item) || !exactKeys(item, ['ref', 'fact']) ||
        !same(item.ref, rawFrom)) fail();
    const producer = published.get(refKey(fromRef));
    if (!producer || producer.prop?.theory !== 'count') fail();
    const body = normalizeCountBody(producer.prop.body, n);
    if (!body || !same(producer.prop.body, body) ||
        !same(item.fact, body)) fail();
    const unknown = body.cells.filter(cell => before[cell] === UNK);
    const knownMines = body.cells.filter(cell => before[cell] === MINE).length;
    const knownSafe = body.cells.filter(cell => before[cell] === SAFE);
    const remaining = body.value - knownMines;
    const conflict = body.side === 'exact'
      ? remaining < 0 || remaining > unknown.length
      : body.side === 'min' ? remaining > unknown.length : remaining < 0;
    if (conflict) fail();
    const value = body.side === 'min' ? Math.max(0, remaining)
      : body.side === 'max' ? Math.min(unknown.length, remaining) : remaining;
    const val = lower(body) && value === unknown.length ? MINE
      : upper(body) && value === 0 ? SAFE : null;
    if (val === null || !unknown.length) fail();
    const expected = unknown.map(cell => ({ cell, val }));
    if (!Array.isArray(step.conclusions) ||
        step.conclusions.length !== expected.length) fail();
    for (let j = 0; j < expected.length; j++)
      if (!exactKeys(step.conclusions[j], ['cell', 'val']) ||
          !same(step.conclusions[j], expected[j])) fail();
    const after = before.slice();
    for (const item of expected) {
      if (before[item.cell] !== UNK) fail();
      after[item.cell] = item.val;
    }
    if (!sameState(entry.after, after) ||
        !same(normalizeReads(entry.reads, n),
          readsForCells(body.cells, before))) fail();
    return {
      kind: 'derive', ruleType: 'count-fill', fromRef,
      body: clone(body), producerRecord: producer,
      conclusions: expected.map(item => ({ ...item })),
      unknownCells: unknown.slice(), knownMines, knownSafe,
      before: before.slice(), after: after.slice(), records: [],
      refs: [clone(rawFrom)], reads: entry.reads, entry, index,
    };
  }

  function readReplay(proof, trace) {
    try {
      if (!completeProof(proof) || !fullTraceShape(proof, trace)) fail();
      const certified = Certificate.verifyProof(clone(proof));
      if (!certified.ok || !plain(certified.trace)) fail();
      const replayed = certified.trace;
      if (!same(trace, replayed) || !fullTraceShape(proof, replayed)) fail();

      const root = proof.root;
      if (!Array.isArray(replayed.steps) || !replayed.steps.length) fail();
      const goal = Certificate.directGoalSteps(replayed, proof.target);
      if (!Array.isArray(goal) || !goal.length) fail();
      const used = new Set(goal.map(entry => entry.index));
      if (used.size !== replayed.steps.length ||
          replayed.steps.some((entry, index) =>
            entry.index !== index || !used.has(index))) fail();

      const N = proof.N, n = N * N;
      const initial = Array.from(proof.facts);
      const clues = proof.clues.map(clue => ({ ...clue }));
      const ctx = {
        ...clone(proof), N, n, facts: initial.slice(),
        clues: clues.map(clue => ({ ...clue })),
        adj: Core.buildAdj(N), p: true,
      };
      const published = new Map();
      const records = [];
      const infoByEntry = new Map();
      let expected = initial.slice();
      let nextBoundId = 1;
      let usedTotal = false;

      for (let index = 0; index < replayed.steps.length; index++) {
        const entry = replayed.steps[index], step = entry?.step;
        if (!plain(entry) || !plain(step) ||
            !same(step, root.steps[index]) ||
            entry.index !== index || entry.scope !== 'root' ||
            entry.version !== 2 || !noChildren(entry.children) ||
            !Array.isArray(entry.before) || !vector(entry.before, n) ||
            !Array.isArray(entry.after) || !vector(entry.after, n) ||
            !sameState(entry.before, expected) ||
            !Array.isArray(entry.premises) ||
            !Array.isArray(entry.refs) ||
            !Array.isArray(entry.facts) ||
            !Array.isArray(entry.reads))
          fail();

        if (step.kind === 'bound') {
          const info = inspectBoundStep(
            entry, step, Array.from(entry.before), published,
            proof, index, n, nextBoundId);
          for (const record of info.records) {
            if (published.has(record.key)) fail();
            published.set(record.key, record);
            records.push(record);
          }
          infoByEntry.set(entry, info);
          if (info.ruleType === 'source' && info.source?.kind === 'total')
            usedTotal = true;
          nextBoundId++;
          expected = info.after.slice();
          continue;
        }
        if (step.kind === 'derive') {
          const info = inspectDeriveFillStep(
            entry, step, Array.from(entry.before), published, index, n);
          infoByEntry.set(entry, info);
          expected = info.after.slice();
          continue;
        }
        if (step.kind !== 'operator' || !handles(step.op) ||
            !exactKeys(step, ['kind', 'op', 'args', 'premises', 'claims', 'children']) ||
            !noChildren(step.children) ||
            entry.provider !== 'composition' ||
            entry.variant !== step.op || entry.trust !== 'atomic' ||
            !Array.isArray(step.premises) || !Array.isArray(step.claims) ||
            entry.premises.length !== step.premises.length ||
            entry.refs.length !== step.premises.length ||
            entry.facts.length !== step.claims.length ||
            !Object.prototype.hasOwnProperty.call(entry.step, 'args'))
          fail();

        const normalizedRefs = [];
        const resolved = [];
        for (let j = 0; j < step.premises.length; j++) {
          const ref = normalizeRef(step.premises[j]);
          const declared = normalizeRef(entry.refs[j]);
          const item = entry.premises[j];
          const itemRef = normalizeRef(item?.ref);
          if (!ref || !declared || !itemRef ||
              !same(ref, declared) || !same(ref, itemRef) ||
              !plain(item.prop)) fail();
          const key = refKey(ref), prior = key && published.get(key);
          if (!prior || !same(item.prop, prior.prop)) fail();
          if (prior.prop.theory === 'count') {
            if (!plain(item.fact) || !same(item.fact, prior.prop.body)) fail();
          } else if (item.fact != null && !same(item.fact, prior.prop.body)) fail();
          normalizedRefs.push(ref);
          resolved.push({
            ref: { ...ref }, prop: clone(prior.prop),
            fact: item.fact == null ? null : clone(item.fact),
            record: prior,
          });
        }

        const before = Array.from(entry.before);
        const factsBefore = replaySnapshotFacts(published);
        const snapshot = {
          st: before.slice(), facts: factsBefore,
          scope: 'root', version: 2,
        };
        let checked;
        try {
          checked = P.operators[step.op].check(ctx, snapshot, {
            step, claims: step.claims, premises: resolved,
          });
        } catch (_) {
          fail();
        }
        if (!checked || typeof checked !== 'object') fail();
        const declaredReads = normalizeReads(entry.reads, n);
        const actualReads = normalizeReads(checked.reads, n);
        if (!declaredReads || !actualReads || !same(declaredReads, actualReads)) fail();

        const after = before.slice(), own = [], ids = new Set();
        for (let j = 0; j < step.claims.length; j++) {
          const claim = step.claims[j];
          if (!exactKeys(claim, ['id', 'prop']) ||
              !Number.isSafeInteger(claim.id) || claim.id < 1 ||
              ids.has(claim.id) || !plain(claim.prop) ||
              typeof claim.prop.theory !== 'string' || !plain(claim.prop.body))
            fail();
          ids.add(claim.id);
          const ref = { kind: 'prop', scope: 'root', id: claim.id };
          const key = refKey(ref);
          if (published.has(key)) fail();
          const expectedFact = {
            kind: 'prop', scope: 'root', id: claim.id,
            content: clone(claim.prop),
          };
          if (!same(entry.facts[j], expectedFact)) fail();
          const body = claim.prop.body;
          if (claim.prop.theory === 'bool') {
            if (!exactKeys(body, ['cell', 'val']) ||
                !Number.isSafeInteger(body.cell) || body.cell < 0 ||
                body.cell >= n || ![SAFE, MINE].includes(body.val) ||
                before[body.cell] !== UNK) fail();
            after[body.cell] = body.val;
          } else if (claim.prop.theory !== 'count' &&
              claim.prop.theory !== P.THEORY) {
            fail();
          }
          const record = {
            ref, key, kind: 'prop', prop: clone(claim.prop),
            fact: claim.prop.theory === 'count' ? clone(body) : null,
            entry, index,
          };
          published.set(key, record);
          records.push(record);
          own.push(record);
        }
        if (!sameState(after, entry.after)) fail();

        infoByEntry.set(entry, {
          kind: 'operator', op: step.op,
          entry, before, after: after.slice(), resolved,
          files: normalizedRefs, records: own,
          factsBefore,
        });
        expected = after;
      }

      if (!sameState(expected, replayed.after) ||
          expected[proof.target.cell] !== proof.target.value) fail();
      if ((proof.total != null) !== usedTotal) fail();
      return {
        proof, trace: replayed, root, N, n, initial, clues, ctx,
        entries: replayed.steps, records, published, infoByEntry,
        scope: 'root',
      };
    } catch (_) {
      return null;
    }
  }

  function segmentLabel(api, segment, state) {
    if (segment.cells.length > 1) return api.group(segment.cells);
    return api.letter(segment.cells[0]);
  }

  function conclusionLabel(api, cells) {
    return cells.length === 1 ? api.letter(cells[0]) : api.group(cells);
  }

  function analyze(proof, trace) {
    try {
      const replay = readReplay(proof, trace);
      if (!replay) return null;
      const info = replay.entries.map(entry => replay.infoByEntry.get(entry));
      if (info.some(item => !item)) return null;
      if (info.some(item => item.kind !== 'operator'))
        return analyzeDerived(proof, trace, replay, info);
      return analyzeLegacy(proof, trace, replay, info);
    } catch (_) {
      return null;
    }
  }

  function analyzeLegacy(proof, trace, replay, info) {
    if (proof.total != null) return null;
    if (info.length !== 2 && info.length !== 3) return null;
    let source = null, allocation = null, consumer = null;
    if (info.length === 2) {
      if (info[0].entry.step.op !== P.OP_SEGMENTS) return null;
      allocation = info[0];
      consumer = info[1];
    } else {
      if (info[0].entry.step.op !== P.OP_MINE_SOURCE ||
          info[1].entry.step.op !== P.OP_SEGMENTS) return null;
      source = info[0];
      allocation = info[1];
      consumer = info[2];
    }
    const consumerOp = consumer.entry.step.op;
    if (consumerOp !== P.OP_EMPTY && consumerOp !== P.OP_FILL) return null;
    if (source) {
      if (source.records.length !== 1 ||
          source.records[0].prop.theory !== 'count' ||
          source.records[0].prop.body?.side !== 'min' ||
          !Number.isSafeInteger(source.records[0].prop.body.value) ||
          source.records[0].prop.body.value < 1) return null;
    }

    const clue = allocation.entry.step.args?.clue;
    if (!plain(clue) || !Number.isSafeInteger(clue.cell) ||
        !Number.isSafeInteger(clue.value)) return null;
    const snapshot = {
      st: allocation.before.slice(), facts: allocation.factsBefore,
      scope: 'root', version: 2,
    };
    const decomposition = P.canonicalSegments(replay.ctx, snapshot, clue);
    if (!decomposition || decomposition.segments.length < 1 ||
        allocation.records.length !== decomposition.segments.length) return null;

    const segments = [];
    for (let index = 0; index < decomposition.segments.length; index++) {
      const canonical = decomposition.segments[index];
      const matching = allocation.records.filter(record =>
        record.prop.theory === P.THEORY &&
        sameCells(record.prop.body?.cells, canonical.cells));
      if (matching.length !== 1) return null;
      const record = matching[0], body = record.prop.body;
      if (body.side !== 'exact' || ![0, 1].includes(body.value) ||
          !same(body.source, canonical.source)) return null;
      const knownMines = canonical.cells.filter(cell =>
        allocation.before[cell] === MINE);
      segments.push({
        index, start: canonical.start, cells: canonical.cells.slice(),
        source: clone(canonical.source), record, value: body.value,
        occupied: body.value === 1, knownMines,
        color: SEGMENT_COLORS[index % SEGMENT_COLORS.length],
        basis: null,
      });
    }

    if (allocation.resolved.length !== (source ? 1 : 0)) return null;
    let sourceBasis = null;
    if (source) {
      const premise = allocation.resolved[0];
      const sourceRecord = source.records[0];
      if (!same(premise.ref, sourceRecord.ref) ||
          premise.prop.theory !== 'count' ||
          !same(premise.prop, sourceRecord.prop)) return null;
      const body = premise.prop.body;
      if (!['min', 'exact'].includes(body.side) ||
          !Array.isArray(body.cells) || !body.cells.length) return null;
      const known = body.cells.filter(cell => allocation.before[cell] === MINE).length;
      const remaining = body.value - known;
      const unknown = body.cells.filter(cell => allocation.before[cell] === UNK);
      const hits = segments.filter(segment =>
        unknown.length > 0 && remaining >= 1 &&
        unknown.every(cell => segment.cells.includes(cell)));
      if (hits.length !== 1) return null;
      if (!hits[0].occupied || hits[0].knownMines.length) return null;
      sourceBasis = {
        kind: 'source',
        clue: { ...source.entry.step.args.clue },
        countBody: clone(body), remaining,
        unknown: unknown.slice(),
      };
      hits[0].basis = sourceBasis;
    }

    const occupied = segments.filter(segment => segment.occupied);
    const zeros = segments.filter(segment => !segment.occupied);
    if (occupied.length !== clue.value) return null;
    for (const segment of segments) {
      if (segment.occupied) {
        if (segment.knownMines.length) {
          if (segment.basis) return null;
          segment.basis = { kind: 'known', cells: segment.knownMines.slice() };
        } else if (!segment.basis) return null;
      } else if (segment.knownMines.length || segment.basis) return null;
    }

    if (consumer.resolved.length !== 1) return null;
    const consumedPremise = consumer.resolved[0];
    if (consumedPremise.prop?.theory !== P.THEORY ||
        !consumedPremise.record ||
        consumedPremise.record.entry !== allocation.entry) return null;
    const consumedIndex = segments.findIndex(segment =>
      same(segment.record.prop, consumedPremise.prop));
    if (consumedIndex < 0) return null;
    const consumed = segments[consumedIndex];
    const expectedValue = consumerOp === P.OP_EMPTY ? 0 : 1;
    if (consumed.value !== expectedValue) return null;

    const conclusions = [];
    for (const record of consumer.records) {
      if (record.prop.theory !== 'bool') return null;
      const { cell, val } = record.prop.body;
      if (val !== (consumerOp === P.OP_EMPTY ? SAFE : MINE)) return null;
      conclusions.push({ cell, val, ref: { ...record.ref } });
    }
    if (!conclusions.length) return null;

    let expectedCells = null;
    if (consumerOp === P.OP_EMPTY) {
      if (consumed.cells.some(cell => consumer.before[cell] === MINE)) return null;
      expectedCells = consumed.cells.filter(cell =>
        consumer.before[cell] === UNK);
    } else {
      const positions = consumed.cells.flatMap((cell, index) =>
        consumer.before[cell] === MINE ? [index] : []);
      if (positions.length < 2) return null;
      const first = positions[0], last = positions[positions.length - 1];
      const between = consumed.cells.slice(first + 1, last);
      if (between.some(cell => consumer.before[cell] === SAFE)) return null;
      expectedCells = between.filter(cell => consumer.before[cell] === UNK);
    }
    if (!expectedCells.length ||
        !sameCells(expectedCells, conclusions.map(item => item.cell)) ||
        !conclusions.some(item =>
          item.cell === proof.target.cell && item.val === proof.target.value))
      return null;

    const usedColors = new Set(segments
      .filter(segment => segment !== consumed && segment.cells.length > 1)
      .map(segment => segment.color));
    const preferred = consumed.color === 'gold' ? 'rose' : 'gold';
    const conclusionColor = usedColors.has(preferred)
      ? SEGMENT_COLORS.find(color =>
        color !== consumed.color && !usedColors.has(color)) || preferred
      : preferred;
    return {
      replay, proof, source, allocation, consumer, clue, segments,
      occupied, zeros, consumed, consumerOp, conclusions,
      conclusionColor,
    };
  }

  function analyzeDerived(proof, trace, replay, info) {
    const allocationPositions = [], consumerPositions = [];
    info.forEach((item, index) => {
      if (item.kind === 'operator' && item.op === P.OP_SEGMENTS)
        allocationPositions.push(index);
      if (item.kind === 'operator' &&
          (item.op === P.OP_EMPTY || item.op === P.OP_FILL))
        consumerPositions.push(index);
    });
    if (allocationPositions.length !== 1 || consumerPositions.length !== 1)
      return null;
    const allocationIndex = allocationPositions[0];
    const allocation = info[allocationIndex];
    const consumerIndex = consumerPositions[0];
    const consumer = info[consumerIndex];
    if (consumerIndex !== allocationIndex + 1) return null;
    const consumerOp = consumer.entry.step.op;
    if (consumerOp !== P.OP_EMPTY && consumerOp !== P.OP_FILL) return null;
    const prefix = info.slice(0, allocationIndex);
    const suffix = info.slice(consumerIndex + 1);
    if (!prefix.length || prefix.some(item => item.kind !== 'bound'))
      return null;
    if (suffix.some(item =>
      item.kind !== 'derive' || item.ruleType !== 'count-fill'))
      return null;

    const clue = allocation.entry.step.args?.clue;
    if (!plain(clue) || !Number.isSafeInteger(clue.cell) ||
        !Number.isSafeInteger(clue.value)) return null;
    const snapshot = {
      st: allocation.before.slice(), facts: allocation.factsBefore,
      scope: 'root', version: 2,
    };
    const decomposition = P.canonicalSegments(replay.ctx, snapshot, clue);
    if (!decomposition || decomposition.segments.length < 1 ||
        allocation.records.length !== decomposition.segments.length) return null;
    const segments = [];
    for (let index = 0; index < decomposition.segments.length; index++) {
      const canonical = decomposition.segments[index];
      const matching = allocation.records.filter(record =>
        record.prop.theory === P.THEORY &&
        sameCells(record.prop.body?.cells, canonical.cells));
      if (matching.length !== 1) return null;
      const record = matching[0], body = record.prop.body;
      if (body.side !== 'exact' || ![0, 1].includes(body.value) ||
          !same(body.source, canonical.source)) return null;
      const knownMines = canonical.cells.filter(cell =>
        allocation.before[cell] === MINE);
      segments.push({
        index, start: canonical.start, cells: canonical.cells.slice(),
        source: clone(canonical.source), record, value: body.value,
        occupied: body.value === 1, knownMines,
        color: SEGMENT_COLORS[index % SEGMENT_COLORS.length],
        basis: null,
      });
    }

    const prefixByEntry = new Map(prefix.map((item, index) => [
      item.entry, { item, index },
    ]));
    for (let index = 0; index < prefix.length; index++) {
      const item = prefix[index];
      if (item.kind !== 'bound') return null;
      if (item.ruleType === 'remainder') {
        const base = prefixByEntry.get(item.base?.record?.entry);
        if (!base || base.index >= index) return null;
        for (const part of item.parts) {
          if (part.kind === 'capacity') continue;
          const producer = prefixByEntry.get(part.record?.entry);
          if (!producer || producer.index >= index) return null;
        }
      } else if (item.ruleType !== 'source') return null;
    }
    for (const premise of allocation.resolved) {
      if (premise.prop?.theory !== 'count') return null;
      const body = normalizeCountBody(premise.prop.body, replay.n);
      if (!body || !same(premise.prop.body, body) ||
          !same(premise.fact, body)) return null;
      if (!['min', 'exact'].includes(body.side) || body.value < 1)
        return null;
      const record = premise.record;
      if (!record || !record.entry) return null;
      const producer = prefixByEntry.get(record.entry);
      if (!producer || !same(body, producer.item.bound)) return null;
      const known = body.cells.filter(cell =>
        allocation.before[cell] === MINE).length;
      const remaining = body.value - known;
      const unknown = body.cells.filter(cell =>
        allocation.before[cell] === UNK);
      if (remaining < 1 || !unknown.length || remaining > unknown.length)
        return null;
      const hits = segments.filter(segment =>
        unknown.every(cell => segment.cells.includes(cell)));
      if (hits.length !== 1) return null;
      const segment = hits[0];
      if (known !== 0 || body.cells.length !== unknown.length ||
          !body.cells.every(cell => segment.cells.includes(cell)))
        return null;
      if (!segment.occupied || segment.knownMines.length || segment.basis)
        return null;
      segment.basis = {
        kind: 'derived', producer: producer.item,
        producerIndex: producer.index, body: clone(body),
        remaining, unknown: unknown.slice(), knownMines: known,
        cells: body.cells.slice(), cardColor: basisCardColor(segment, body),
      };
    }

    const occupied = segments.filter(segment => segment.occupied);
    const zeros = segments.filter(segment => !segment.occupied);
    if (occupied.length !== clue.value) return null;
    for (const segment of segments) {
      if (segment.occupied) {
        if (segment.knownMines.length) {
          if (segment.basis) return null;
          segment.basis = { kind: 'known', cells: segment.knownMines.slice() };
        } else if (!segment.basis) return null;
      } else if (segment.knownMines.length || segment.basis) return null;
    }

    if (consumer.resolved.length !== 1) return null;
    const consumedPremise = consumer.resolved[0];
    if (consumedPremise.prop?.theory !== P.THEORY ||
        !consumedPremise.record ||
        consumedPremise.record.entry !== allocation.entry) return null;
    const consumedIndex = segments.findIndex(segment =>
      same(segment.record.prop, consumedPremise.prop));
    if (consumedIndex < 0) return null;
    const consumed = segments[consumedIndex];
    const expectedValue = consumerOp === P.OP_EMPTY ? 0 : 1;
    if (consumed.value !== expectedValue) return null;
    const consumerConclusions = [];
    for (const record of consumer.records) {
      if (record.prop.theory !== 'bool') return null;
      const { cell, val } = record.prop.body;
      if (val !== (consumerOp === P.OP_EMPTY ? SAFE : MINE)) return null;
      consumerConclusions.push({ cell, val, ref: { ...record.ref } });
    }
    if (!consumerConclusions.length) return null;
    let expectedCells = null;
    if (consumerOp === P.OP_EMPTY) {
      if (consumed.cells.some(cell => consumer.before[cell] === MINE))
        return null;
      expectedCells = consumed.cells.filter(cell =>
        consumer.before[cell] === UNK);
    } else {
      const positions = consumed.cells.flatMap((cell, index) =>
        consumer.before[cell] === MINE ? [index] : []);
      if (positions.length < 2) return null;
      const first = positions[0], last = positions[positions.length - 1];
      const between = consumed.cells.slice(first + 1, last);
      if (between.some(cell => consumer.before[cell] === SAFE)) return null;
      expectedCells = between.filter(cell => consumer.before[cell] === UNK);
    }
    if (!expectedCells.length ||
        !sameCells(expectedCells, consumerConclusions.map(item => item.cell)))
      return null;

    const suffixInfo = [];
    for (const item of suffix) {
      if (!item.producerRecord || !item.producerRecord.entry) return null;
      const producer = prefixByEntry.get(item.producerRecord.entry);
      if (!producer || !same(item.body, producer.item.bound)) return null;
      suffixInfo.push({
        ...item, producerIndex: producer.index, producer: producer.item,
      });
    }
    const allAssignments = [
      ...consumerConclusions,
      ...suffixInfo.flatMap(item => item.conclusions),
    ];
    if (!allAssignments.some(item =>
      item.cell === proof.target.cell && item.val === proof.target.value))
      return null;
    const finalConclusions = suffixInfo.length
      ? suffixInfo[suffixInfo.length - 1].conclusions
        .map(item => ({ cell: item.cell, val: item.val }))
      : consumerConclusions.map(item => ({ cell: item.cell, val: item.val }));
    if (!finalConclusions.some(item =>
      item.cell === proof.target.cell && item.val === proof.target.value))
      return null;
    const usedColors = new Set(segments
      .filter(segment => segment !== consumed && segment.cells.length > 1)
      .map(segment => segment.color));
    const preferred = consumed.color === 'gold' ? 'rose' : 'gold';
    const conclusionColor = usedColors.has(preferred)
      ? SEGMENT_COLORS.find(color =>
        color !== consumed.color && !usedColors.has(color)) || preferred
      : preferred;
    return {
      replay, proof, source: null, allocation, consumer, clue, segments,
      occupied, zeros, consumed, consumerOp, conclusions: finalConclusions,
      consumerConclusions: consumerConclusions.map(item => ({ ...item })),
      conclusionColor, prefix, suffix: suffixInfo, derivedPrefix: true,
    };
  }

  function externalPremises(entries, records) {
    const owned = new Set(records.map(record => record.key));
    const output = [], seen = new Set();
    for (const entry of entries) {
      for (const ref of entry.refs || []) {
        const key = refKey(ref);
        if (!key || owned.has(key) || seen.has(key)) continue;
        seen.add(key);
        output.push({ ...ref });
      }
    }
    return output;
  }

  function allocationTitle(api, analysis) {
    if (!analysis.occupied.length) return '这些段都没有雷';
    const names = analysis.occupied.map(segment => {
      const name = segmentLabel(api, segment, analysis.allocation.before);
      return segment.cells.length === 1 ? `${name}所在段` : name;
    });
    const result = names.join('、') +
      (names.length === 1 ? '恰有一组雷' : '各恰有一组雷');
    return result + (analysis.zeros.length ? '，其余段没有雷' : '');
  }

  function allocationExplanation(api, analysis) {
    const clue = api.clue(analysis.clue.cell);
    const lines = [
      '[P] 数字表示八邻环上有几组连续雷；每一组雷至少有一颗雷，' +
        '沿环相邻的雷属于同一组，已知空格和盘外位置会把环切开。',
    ];
    if (analysis.clue.value === 0) {
      lines.push(`${clue}的读数是 0。[P] 数字 0 表示环上没有任何连续雷组，` +
        '因此各段都没有雷。');
      return lines;
    }
    const evidence = analysis.occupied.map(segment => {
      const name = segmentLabel(api, segment, analysis.allocation.before);
      const label = name;
      if (segment.basis.kind === 'known')
        return segment.cells.length === 1
          ? `${label}是雷，并且单独成段，所以这段有一组雷`
          : `${label}里已经有雷，所以这段至少有一组雷`;
      const sourceClue = api.clue(segment.basis.clue.cell);
      const value = segment.basis.clue.value;
      const known = segment.basis.countBody.cells.filter(cell =>
        analysis.allocation.before[cell] === MINE).length;
      const remaining = known === 0
        ? '这些邻格里还没有已知雷，因此未定格里至少有一颗雷。'
        : `眼前只有${word(known)}颗已知雷，因此未定格里还得有雷。`;
      return `${sourceClue}数到${word(value)}组连续雷，所以它周围至少有${word(value)}颗雷。` +
        remaining +
        `这些未定格全落在${label}里，所以这段至少有一组雷`;
    });
    lines.push(`${clue}一共有${word(analysis.clue.value)}组连续雷。${evidence.join('；')}。`);
    if (analysis.clue.value === 1) {
      lines.push('既然这一段已经保证有雷，它就已经满足全部雷组；' +
        '唯一的雷组就在这段里，其余分离段没有雷组。');
    } else {
      lines.push('分离段之间隔着已知空格或盘外位置，雷组不能跨过切口。' +
        `这${word(analysis.occupied.length)}条已保证有雷的段已经分别占住一组，` +
        `合计满足全部${word(analysis.clue.value)}组连续雷；` +
        '所以这些段各恰有一组连续雷，其余分离段没有雷组。');
    }
    return lines;
  }

  function allocationContent(api, analysis) {
    const lines = allocationExplanation(api, analysis);
    lines.push(`这一关系的通用说明见${api.wiki('p-segment-group-budget',
      '被雷占用的分离段各恰有一组雷')}。`);
    return {
      title: allocationTitle(api, analysis),
      text: lines,
      figureCaption: '图中同一底色表示环上同一条连续段；多格段分别用不同底色区分，已知雷保持旗或雷的格面。',
    };
  }

  function emptyContent(api, analysis) {
    const cells = analysis.conclusions.map(item => item.cell);
    const name = conclusionLabel(api, cells);
    const lines = allocationExplanation(api, analysis);
    if (cells.length === 1) {
      lines.push(`${name}所在的分离段没有雷组；没有雷组就是这一段没有任何雷，所以${name}为空。`);
    } else {
      lines.push('这条分离段没有雷组；没有雷组就是这一段没有任何雷，' +
        `所以其中尚未确定的${name}全为空。`);
    }
    lines.push(`这一关系的通用说明见${api.wiki('p-segment-group-budget',
      '被雷占用的分离段各恰有一组雷')}。`);
    return {
      title: cells.length === 1 ? `${name}为空` : `${name}全为空`,
      text: lines,
      figureCaption: '同一底色表示环上的分离段；推出的空格用字母或另一色区标出。',
    };
  }

  function fillContent(api, analysis, firstNumber) {
    const cells = analysis.conclusions.map(item => item.cell);
    const name = conclusionLabel(api, cells);
    const clue = api.clue(analysis.clue.cell);
    return {
      title: cells.length === 1 ? `${name}是雷` : `${name}全是雷`,
      text: [
        `由第 ${firstNumber} 张图卡，${clue}周围这条连续段恰有一组雷。`,
        `沿环看，这段里最前和最后的已有雷之间夹着${name}。` +
          '这两处已有雷要仍连成同一组，中间必须一格接一格全是雷，' +
          `所以${cells.length === 1 ? `${name}是雷` : `${name}全是雷`}。`,
        `这一关系的通用说明见${api.wiki('p-segment-group-between-flags',
          '同一段恰有一组雷时两雷之间全为雷')}。`,
      ],
      figureCaption: '同一底色标出两处已有雷之间推出的连续雷格。',
    };
  }

  function boundPhrase(body) {
    return `${sideText(body.side)} ${body.value} 颗雷`;
  }

  function referenceLabel(api, cells) {
    return cells.length === 1 ? api.letter(cells[0]) : api.group(cells);
  }

  function regionName(color) {
    return View.PROOF_REGION_NAMES[color] || '着色区域';
  }

  function entryAssignments(entry) {
    const output = [];
    for (let cell = 0; cell < entry.after.length; cell++)
      if (entry.after[cell] !== entry.before[cell])
        output.push({ cell, val: entry.after[cell] });
    return output;
  }

  function deriveCardPlan(analysis, start) {
    const groups = [];
    const prefix = analysis.prefix;
    for (let index = 0; index < prefix.length;) {
      const info = prefix[index];
      if (info.ruleType === 'source' && index + 1 < prefix.length) {
        const next = prefix[index + 1];
        if (next.ruleType === 'remainder' &&
            next.base?.record?.entry === info.entry) {
          groups.push({
            kind: 'bounds', infos: [info, next],
            entries: [info.entry, next.entry],
          });
          index += 2;
          continue;
        }
      }
      groups.push({ kind: 'bound', infos: [info], entries: [info.entry] });
      index += 1;
    }
    if (analysis.consumerOp === P.OP_EMPTY) {
      groups.push({
        kind: 'segments-empty',
        infos: [analysis.allocation, analysis.consumer],
        entries: [analysis.allocation.entry, analysis.consumer.entry],
      });
    } else {
      groups.push({
        kind: 'segments', infos: [analysis.allocation],
        entries: [analysis.allocation.entry],
      });
      groups.push({
        kind: 'consumer', infos: [analysis.consumer],
        entries: [analysis.consumer.entry],
      });
    }
    for (const item of analysis.suffix)
      groups.push({ kind: 'suffix', infos: [item], entries: [item.entry] });
    const byEntryIndex = new Map();
    groups.forEach((group, index) => {
      group.number = start + index;
      for (const entry of group.entries)
        byEntryIndex.set(entry.index, group.number);
    });
    return { groups, byEntryIndex };
  }

  function groupRecords(analysis, group) {
    return group.entries.flatMap(entry =>
      analysis.replay.records.filter(record => record.entry === entry));
  }

  function derivedCardReferences(analysis, plan) {
    const refs = [];
    for (const group of plan.groups) {
      const list = new Set();
      for (const entry of group.entries) {
        for (const ref of entry.refs || []) {
          const key = refKey(ref);
          if (!key) continue;
          const record = analysis.replay.published.get(key);
          if (!record) continue;
          const owner = plan.byEntryIndex.get(record.entry.index);
          if (owner !== undefined && owner !== group.number) list.add(owner);
        }
        const readCells = new Set((entry.reads || []).map(item => item.cell));
        for (const prior of analysis.replay.entries) {
          if (prior.index >= entry.index) break;
          if (prior.after.some((value, cell) =>
            value !== prior.before[cell] && readCells.has(cell))) {
            const owner = plan.byEntryIndex.get(prior.index);
            if (owner !== undefined && owner !== group.number) list.add(owner);
          }
        }
      }
      refs.push([...list].filter(number => number < group.number)
        .sort((a, b) => a - b));
    }
    return refs;
  }

  const PUBLIC_INPUT_KEYS = Object.freeze([
    'N', 'rows', 'target', 'evidence', 'p', 'total',
    'multi', 'liar', 'wall', 'e', 'snake', 'balance',
    'cancellation', 'coloring', 'cross', 'reach', 'domino',
    'conn', 'outside', 'quad', 'triple',
  ]);
  const INACTIVE_PUBLIC_FLAGS = Object.freeze([
    'multi', 'liar', 'wall', 'e', 'snake', 'balance',
    'cancellation', 'cross', 'domino', 'conn', 'outside', 'quad', 'triple',
  ]);

  function validateInputBinding(proof, trace, input) {
    // The public page sends the complete reading flags for the board (most
    // false/default) and may omit or null neutral fields; the selected
    // evidence carries the only authorized total item. Accept that production
    // envelope without widening clue/rule/total authorization or unknown
    // fields, while preserving the original (proof.total != null) === totalSeen
    // binding semantics for legitimate chains.
    if (!fields(input, PUBLIC_INPUT_KEYS) || input.p !== true ||
        !Object.keys(input).every(key => PUBLIC_INPUT_KEYS.includes(key)) ||
        Object.getOwnPropertySymbols(input).length !== 0) return false;
    for (const flag of INACTIVE_PUBLIC_FLAGS) {
      if (own(input, flag)) {
        const value = input[flag];
        if (value !== false && value !== undefined && value !== null)
          return false;
      }
    }
    if (own(input, 'coloring') && input.coloring !== undefined &&
        input.coloring !== null && input.coloring !== 'checker') return false;
    if (own(input, 'reach') && input.reach !== undefined &&
        input.reach !== null && input.reach !== 2) return false;
    if (input.N !== proof.N ||
        !same(input.rows, proof.rows) ||
        !same(input.target, proof.target) ||
        !Array.isArray(input.evidence) ||
        !plain(trace) || !same(trace.target, proof.target) ||
        !Array.isArray(trace.steps) || !trace.steps.length ||
        !sameState(trace.before, Array.from(Core.parseRows(input.N, input.rows))) ||
        trace.after[input.target.cell] !== input.target.value) return false;
    const clues = [];
    let totalSeen = false;
    let evidenceTotal = null;
    for (const item of input.evidence) {
      if (exactKeys(item, ['kind', 'cell', 'value', 'p']) &&
          item.kind === 'clue' && item.p === true &&
          Number.isSafeInteger(item.cell) && Number.isSafeInteger(item.value)) {
        clues.push({ cell: item.cell, value: item.value });
      } else if (exactKeys(item, ['kind', 'value']) && item.kind === 'total' &&
          Number.isSafeInteger(item.value)) {
        if (totalSeen) return false;
        totalSeen = true;
        evidenceTotal = item.value;
      } else return false;
    }
    if (!clues.length || !same(clues, proof.clues)) return false;
    if ((proof.total != null) !== totalSeen) return false;
    if (totalSeen && proof.total !== evidenceTotal) return false;
    if (own(input, 'total')) {
      const topTotal = input.total;
      if (topTotal !== undefined && topTotal !== null) {
        if (!Number.isSafeInteger(topTotal) || !totalSeen ||
            topTotal !== evidenceTotal) return false;
      }
    }
    return true;
  }

  function sourceContent(api, analysis, info) {
    const body = info.bound;
    const cells = body.cells;
    const count = api.count(body);
    const region = api.group(cells);
    if (info.source.kind === 'total') {
      const total = analysis.proof.total;
      const flags = info.before.filter(value => value === MINE).length;
      return {
        title: count,
        text: [
          `原提示给出全盘共有 ${total} 颗雷。盘面上已有 ${flags} 面旗，` +
            `其余未定格里还有 ${body.value} 颗雷。`,
          `这些未定格正好是图中的${region}，共 ${cells.length} 格，所以${count}。`,
        ],
        figureCaption: `图中${api.group(cells)}标出这些未定格；盘面的旗和已知空格保持原样。`,
      };
    }
    return {
      title: count,
      text: [
        `图中${region}由 ${cells.length} 个未定格组成；每一格最多放一颗雷，` +
          `所以${count}。`,
      ],
      figureCaption: `图中${api.group(cells)}标出这组未定格。`,
    };
  }

  function remainderPartLines(api, analysis, info, plan, currentNumber) {
    const lines = [];
    const labels = [];
    let partSum = 0;
    for (const part of info.parts) {
      const partBody = part.body;
      partSum += partBody.value;
      const partLabel = referenceLabel(api, partBody.cells);
      labels.push(partLabel);
      if (part.kind === 'capacity') {
        lines.push(`${partLabel}共 ${partBody.cells.length} 格，每格最多放一颗雷，` +
          `所以${partLabel}至多放 ${partBody.value} 颗雷。`);
      } else {
        const owner = plan.byEntryIndex.get(part.record?.entry?.index);
        lines.push(owner === currentNumber
          ? `其中${partLabel}${boundPhrase(partBody)}。`
          : `由第 ${owner} 张图卡，${partLabel}${boundPhrase(partBody)}。`);
      }
    }
    return { lines, partSum, labels };
  }

  function remainderRelationText(resultLabel, baseBody, body, partSum, partLabels) {
    const baseCount = baseBody.cells.length;
    const parts = partLabels.join('、');
    const all = `${parts}和${resultLabel}`;
    const partAmount = partLabels.length === 1 ? parts : `${parts}合起来`;
    if (body.side === 'min') {
      return `${all}合起来正好是这 ${baseCount} 个未定格；` +
        `${partAmount}放不下全部 ${baseBody.value} 颗雷，` +
        `所以${resultLabel}里至少还有 ${body.value} 颗雷。`;
    }
    if (body.side === 'max') {
      return `${all}合起来正好是这 ${baseCount} 个未定格；` +
        `${partAmount}至少有 ${partSum} 颗雷，这 ${baseCount} 格` +
        `${boundPhrase(baseBody)}，所以${resultLabel}里至多有 ${body.value} 颗雷。`;
    }
    return `${all}合起来正好是这 ${baseCount} 个未定格；` +
      `${partAmount}恰有 ${partSum} 颗雷，这 ${baseCount} 格` +
      `${boundPhrase(baseBody)}，所以${resultLabel}里恰有 ${body.value} 颗雷。`;
  }

  function remainderContent(api, analysis, info, plan) {
    const body = info.bound;
    const result = api.count(body);
    const resultLabel = referenceLabel(api, body.cells);
    const baseNo = plan.byEntryIndex.get(info.base.record.entry.index);
    const currentNo = plan.byEntryIndex.get(info.entry.index);
    const baseBody = info.base.body;
    const lines = [
      `由第 ${baseNo} 张图卡，那 ${baseBody.cells.length} 个未定格${boundPhrase(baseBody)}。`,
    ];
    const parts = remainderPartLines(api, analysis, info, plan, currentNo);
    lines.push(...parts.lines);
    lines.push(remainderRelationText(resultLabel, baseBody, body,
      parts.partSum, parts.labels));
    return {
      title: result,
      text: lines,
      figureCaption: `图中${api.group(body.cells)}是这次得到的格组；` +
        '其余色区是一起从上一张图卡的计数里排除的格子。',
    };
  }

  function boundGroupContent(api, analysis, group, plan) {
    if (group.infos.length === 1) {
      const info = group.infos[0];
      return info.ruleType === 'source'
        ? sourceContent(api, analysis, info)
        : remainderContent(api, analysis, info, plan);
    }
    const sourceInfo = group.infos[0];
    const remainder = group.infos[1];
    const body = remainder.bound;
    const result = api.count(body);
    const resultLabel = referenceLabel(api, body.cells);
    const baseBody = remainder.base.body;
    const lines = [];
    if (sourceInfo.source.kind === 'total') {
      const total = analysis.proof.total;
      const flags = sourceInfo.before.filter(value => value === MINE).length;
      lines.push(`原提示给出全盘共有 ${total} 颗雷。盘面上已有 ${flags} 面旗，` +
        `其余 ${baseBody.cells.length} 个未定格恰有 ${baseBody.value} 颗雷。`);
    } else {
      lines.push(`图中这 ${baseBody.cells.length} 个未定格每格最多放一颗雷，` +
        `合起来至多放 ${baseBody.value} 颗雷。`);
    }
    const parts = remainderPartLines(api, analysis, remainder, plan, group.number);
    lines.push(...parts.lines);
    lines.push(remainderRelationText(resultLabel, baseBody, body,
      parts.partSum, parts.labels));
    return {
      title: result,
      text: lines,
      figureCaption: '图中标出的色区对应正文里的颜色名称；盘面的旗和已知空格保持原样。',
    };
  }

  function allocationDerivedContent(api, analysis, plan, mergedEmpty) {
    const clue = api.clue(analysis.clue.cell);
    const labels = analysis.segments.map(segment =>
      segmentLabel(api, segment, analysis.allocation.before));
    const markers = new Map();
    for (const [index, segment] of analysis.segments.entries()) {
      if (segment.basis?.kind === 'derived' &&
          !sameCellSet(segment.basis.unknown, segment.cells)) {
        markers.set(index, segment.basis.unknown.map(cell => api.letter(cell)));
      }
    }
    const emptyCells = mergedEmpty
      ? analysis.consumerConclusions.map(item => item.cell) : [];
    const emptyLabel = mergedEmpty ? labels[analysis.consumed.index] : null;
    const lines = [
      '在 [P] 中，已知空格和盘外位置把线索的八邻环切成若干条分离段，' +
        '每个切口两侧的雷组互不相连，所以整圈的连续雷组数就是各段连续雷组数相加的结果。',
      `${clue}的读数是${word(analysis.clue.value)}组连续雷。` +
        `沿八邻环看，被已知空格和盘外位置切开后得到 ${analysis.segments.length} 条分离段。`,
    ];
    for (const [index, segment] of analysis.segments.entries()) {
      const label = labels[index];
      const size = segment.cells.length === 1
        ? `${label}自己是一段（1 格）` : `${label}是一段（${segment.cells.length} 格）`;
      if (!segment.occupied) {
        lines.push(`${size}；这段没有已知雷，也没有图卡保证它有雷。`);
        continue;
      }
      if (segment.basis.kind === 'known') {
        lines.push(segment.cells.length === 1
          ? `${size}；${label}是雷，并且单独成段，所以这段有一组连续雷。`
          : `${size}；${label}里已经有已知雷，所以这段至少有一组连续雷。`);
        continue;
      }
      const producerEntry = analysis.prefix[segment.basis.producerIndex]?.entry;
      const producerNo = plan.byEntryIndex.get(producerEntry?.index);
      if (sameCellSet(segment.basis.unknown, segment.cells)) {
        lines.push(`${size}；由第 ${producerNo} 张图卡，这段里至少有 ` +
          `${segment.basis.remaining} 颗雷，所以这一段至少有一组连续雷。`);
      } else {
        const markerText = markers.get(index).join('、');
        lines.push(`${size}；第 ${producerNo} 张图卡中` +
          `${regionName(segment.basis.cardColor)}标出的 ${segment.basis.unknown.length} 格` +
          `（本卡标为 ${markerText}，都仍未定）全在这段里，这 ` +
          `${segment.basis.unknown.length} 格里至少有 ${segment.basis.remaining} 颗雷，` +
          `所以这一段至少有一组连续雷。`);
      }
    }
    const occupied = analysis.occupied;
    const zeros = analysis.zeros;
    const occupiedNames = occupied.map(segment => labels[segment.index]).join('、');
    const zeroNames = zeros.map(segment => labels[segment.index]).join('、');
    const groupConclusion = occupied.length === 1
      ? `${occupiedNames}恰有一组连续雷`
      : `${occupiedNames}各恰有一组连续雷`;
    if (analysis.clue.value === 0) {
      lines.push(`${clue}的读数是 0，[P] 数字 0 表示环上没有任何连续雷组，因此各段都没有雷。`);
    } else if (occupied.length === analysis.clue.value) {
      if (occupied.length === 1) {
        lines.push(`图中已保证至少有一组连续雷的分离段是${occupiedNames}。` +
          `${clue}的读数只有${word(analysis.clue.value)}组，已被${occupiedNames}占满，` +
          `所以${groupConclusion}。`);
      } else {
        lines.push(`图中已保证至少有一组连续雷的分离段有：${occupiedNames}。` +
          `${clue}的读数是${word(analysis.clue.value)}组，已被这 ` +
          `${occupied.length} 条段占满，所以${groupConclusion}。`);
      }
    }
    if (mergedEmpty) {
      const emptyText = `${emptyLabel}${emptyCells.length === 1 ? '为空' : '全为空'}`;
      if (analysis.clue.value === 0) {
        lines.push(`其中${zeroNames}没有连续雷组，也就没有任何雷，所以${emptyText}。`);
      } else if (zeros.length === 1) {
        lines.push(`${zeroNames}没有连续雷组，也就没有任何雷，所以${emptyText}。`);
      } else {
        lines.push(`其余分离段没有连续雷组；其中${emptyLabel}没有连续雷组，` +
          `也就没有任何雷，所以${emptyText}。`);
      }
    } else if (analysis.clue.value !== 0 && zeros.length) {
      lines.push('其余分离段没有连续雷组。');
    }
    lines.push(`这一关系的通用说明见${api.wiki('p-segment-group-budget',
      '被雷占用的分离段各恰有一组雷')}。`);
    let title;
    if (!mergedEmpty) {
      title = allocationTitle(api, analysis);
    } else {
      const emptyTitle = `${emptyLabel}${emptyCells.length === 1 ? '为空' : '全为空'}`;
      const titleNames = occupied.map(segment => {
        const label = labels[segment.index];
        return segment.cells.length === 1 ? `${label}所在段` : label;
      }).join('、');
      if (!occupied.length) title = emptyTitle;
      else if (occupied.length === 1)
        title = `${titleNames}恰有一组雷，${emptyTitle}`;
      else
        title = `${titleNames}各恰有一组雷，${emptyTitle}`;
    }
    return {
      title,
      text: lines,
      figureCaption: '图中同一底色表示环上同一条连续段；多格段用不同底色区分，' +
        '单格段与关键未定格用字母标出，已知雷保持旗面。',
    };
  }

  function consumerDerivedContent(api, analysis, plan) {
    const allocationNo = plan.byEntryIndex.get(analysis.allocation.entry.index);
    const empty = analysis.consumerOp === P.OP_EMPTY;
    const cells = analysis.consumerConclusions.map(item => item.cell);
    const label = referenceLabel(api, cells);
    const title = empty
      ? (cells.length === 1 ? `${label}为空` : `${label}全为空`)
      : (cells.length === 1 ? `${label}是雷` : `${label}全是雷`);
    const lines = [
      `由第 ${allocationNo} 张图卡，${api.clue(analysis.clue.cell)}的八邻环上，` +
        `${label}所在的分离段恰有 ${analysis.consumed.value} 组连续雷。`,
    ];
    if (empty) {
      lines.push('这段的连续雷组数是 0；没有连续雷组就是这一段没有任何雷，' +
        `所以这段里尚未确定的${label}为空。`);
    } else {
      lines.push('同一段恰有一组连续雷时，这段里最前和最后的已有雷之间不能出现空格，' +
        `否则同一组会被断开；所以夹在它们之间的${label}全是雷。`);
    }
    lines.push(`这一关系的通用说明见${api.wiki(
      empty ? 'p-segment-group-budget' : 'p-segment-group-between-flags',
      empty ? '被雷占用的分离段各恰有一组雷' : '同一段恰有一组雷时两雷之间全为雷')}。`);
    return {
      title,
      text: lines,
      figureCaption: `图中${api.group(cells)}标出这段里刚推出的${empty ? '空格' : '雷格'}。`,
    };
  }

  function derivedStateCells(analysis, info, plan) {
    const safe = [], mines = [];
    const cardFor = new Map();
    for (const cell of info.body.cells) {
      const val = info.before[cell];
      if (val !== SAFE && val !== MINE) continue;
      if (analysis.proof.facts[cell] === val) continue;
      let number = null;
      for (const entry of analysis.replay.entries) {
        if (entry.index >= info.entry.index) break;
        if (entry.after[cell] !== entry.before[cell] &&
            entry.after[cell] === val)
          number = plan.byEntryIndex.get(entry.index) ?? number;
      }
      if (number === null) continue;
      cardFor.set(cell, number);
      if (val === SAFE) safe.push(cell);
      else mines.push(cell);
    }
    return { safe, mines, cardFor };
  }

  function suffixContent(api, analysis, info, plan) {
    const producerEntry = analysis.prefix[info.producerIndex]?.entry;
    const producerNo = plan.byEntryIndex.get(producerEntry?.index);
    const cells = info.conclusions.map(item => item.cell);
    const val = info.conclusions[0].val;
    const label = referenceLabel(api, cells);
    const title = cells.length === 1
      ? `${label}${val === MINE ? '是雷' : '为空'}`
      : `${label}${val === MINE ? '全是雷' : '全为空'}`;
    const state = derivedStateCells(analysis, info, plan);
    const lines = [
      `由第 ${producerNo} 张图卡，那 ${info.body.cells.length} 格${boundPhrase(info.body)}。`,
    ];
    if (info.knownMines) {
      lines.push(`其中盘面上已有 ${info.knownMines} 颗已知雷，已经算在这 ${info.body.value} 颗里。`);
    }
    const pushChanged = (list, safe) => {
      const groups = new Map();
      for (const cell of list) {
        const number = state.cardFor.get(cell);
        if (!groups.has(number)) groups.set(number, []);
        groups.get(number).push(cell);
      }
      const parts = [...groups].sort((a, b) => a[0] - b[0]).map(([number, group]) =>
        `由第 ${number} 张图卡，${group.map(cell => api.letter(cell)).join('、')}` +
        `${safe ? '已经为空' : '已经是雷'}`);
      if (parts.length) lines.push(parts.join('；') + '。');
    };
    pushChanged(state.safe, true);
    pushChanged(state.mines, false);
    const unknown = info.conclusions.length;
    const remainingMines = info.body.value - info.knownMines;
    lines.push('这里用的是雷的颗数，不是 [P] 的连续雷组数；' +
      (val === MINE
        ? `剩下的 ${unknown} 个未知格正好要放下 ${remainingMines} 颗雷，` +
          `所以${label}${cells.length === 1 ? '是雷' : '全是雷'}。`
        : `剩下的 ${unknown} 个未知格里不能再有雷，` +
          `所以${label}${cells.length === 1 ? '为空' : '全为空'}。`));
    return {
      title,
      text: lines,
      figureCaption: `图中${api.group(cells)}标出这张图卡推出的${val === MINE ? '雷格' : '空格'}。`,
    };
  }

  function derivedCardProof(number, entries, records, premises, references, assignments) {
    return {
      number,
      scope: 'root',
      role: 'derive',
      atoms: entries.map(entry => entry.step.op || entry.step.rule?.type),
      conclusions: records.map(record => ({ ...record.ref })),
      assignments: assignments.map(item => ({ cell: item.cell, val: item.val })),
      premises,
      cardReferences: references.slice(),
      recordIndices: entries.map(entry => entry.index),
    };
  }

  function validateDerivedCards(proof, analysis, cards, items, plan) {
    const entries = analysis.replay.entries;
    if (!Array.isArray(cards) || cards.length !== plan.groups.length) return false;
    if (!Array.isArray(items) || items.length !== cards.length) return false;
    const flatIndices = cards.flatMap(card => card.recordIndices || []);
    if (!same(flatIndices, entries.map(entry => entry.index)) ||
        new Set(flatIndices).size !== flatIndices.length) return false;
    const expectedRefs = derivedCardReferences(analysis, plan);
    const expectedConclusions = entries.flatMap(entry => entry.facts.map(fact => ({
      kind: fact.kind, scope: fact.scope, id: fact.id,
    })));
    if (!same(cards.flatMap(card => card.proof?.conclusions || []), expectedConclusions))
      return false;
    const expectedAssignments = entries.flatMap(entryAssignments);
    if (!same(cards.flatMap(card => card.proof?.assignments || []), expectedAssignments))
      return false;
    for (let i = 0; i < cards.length; i++) {
      const card = cards[i], group = plan.groups[i];
      const groupConclusions = group.entries.flatMap(entry => entry.facts.map(fact => ({
        kind: fact.kind, scope: fact.scope, id: fact.id,
      })));
      const groupAssignments = group.entries.flatMap(entryAssignments);
      const records = groupRecords(analysis, group);
      if (!card || card.number !== group.number || card.scope !== 'root' ||
          card.role !== 'derive' || !Array.isArray(card.recordIndices) ||
          !same(card.recordIndices, group.entries.map(entry => entry.index)) ||
          !plain(card.proof) || card.proof.number !== card.number ||
          card.proof.scope !== 'root' || card.proof.role !== 'derive' ||
          !same(card.proof.recordIndices, card.recordIndices) ||
          !same(card.proof.atoms, group.entries.map(entry =>
            entry.step.op || entry.step.rule?.type)) ||
          !same(card.proof.conclusions, groupConclusions) ||
          !same(card.proof.assignments, groupAssignments) ||
          !same(card.proof.cardReferences, expectedRefs[i]) ||
          !same(card.proof.premises, externalPremises(group.entries, records)) ||
          !items[i] || items[i].card !== card ||
          !Array.isArray(items[i].entries) ||
          !same(items[i].entries.map(entry => entry.index),
            group.entries.map(entry => entry.index)) ||
          !sameState(card.before, group.entries[0].before) ||
          !sameState(card.after, group.entries[group.entries.length - 1].after))
        return false;
      const title = stripHtml(card.title).trim();
      if (!title || /[?？]\s*$/.test(title) ||
          BANNED.test(title + stripHtml(card.text) + stripHtml(card.figureCaption)))
        return false;
      if (group.kind === 'segments-empty' || group.kind === 'segments' ||
          group.kind === 'consumer') {
        if (!card.opts.clueBadges.has(analysis.clue.cell)) return false;
      }
      if (i < cards.length - 1 && card.after[proof.target.cell] !== UNK) return false;
      if (i === cards.length - 1 &&
          card.after[proof.target.cell] !== proof.target.value) return false;
    }
    const segmentsIndex = plan.groups.findIndex(group =>
      group.kind === 'segments-empty' || group.kind === 'segments');
    if (segmentsIndex < 0) return false;
    const segmentCard = cards[segmentsIndex];
    for (const segment of analysis.segments) {
      if (segment.cells.length < 2) continue;
      if (!segment.cells.every(cell => segmentCard.opts.regionColors.has(cell)))
        return false;
      const colors = new Set(segment.cells.map(cell =>
        segmentCard.opts.regionColors.get(cell)));
      if (colors.size !== 1 || [...colors][0] !== segment.color) return false;
      if (segment.basis?.kind === 'derived' &&
          !sameCellSet(segment.basis.unknown, segment.cells)) {
        for (const cell of segment.basis.unknown) {
          if (!segmentCard.opts.letters.has(cell) ||
              segmentCard.after[cell] !== UNK ||
              segmentCard.opts.regionColors.get(cell) !== segment.color)
            return false;
        }
      }
    }
    const last = cards[cards.length - 1];
    const lastGroup = plan.groups[plan.groups.length - 1];
    if (lastGroup.kind === 'suffix' || lastGroup.kind === 'consumer') {
      const finalAssignments = lastGroup.entries.flatMap(entryAssignments);
      const finalCells = finalAssignments.map(item => item.cell);
      if (!finalCells.length) return false;
      const finalVal = finalAssignments[0].val;
      if (finalCells.length > 1) {
        if (!finalCells.every(cell => last.opts.regionColors.has(cell))) return false;
        const colors = new Set(finalCells.map(cell => last.opts.regionColors.get(cell)));
        if (colors.size !== 1 ||
            [...colors][0] !== analysis.conclusionColor) return false;
        const region = View.PROOF_REGION_NAMES[analysis.conclusionColor];
        const expectedTitle = region + (finalVal === SAFE ? '全为空' : '全是雷');
        if (!region || stripHtml(last.title).trim() !== expectedTitle) return false;
      } else {
        const expectedTitle = last.opts.letters.get(finalCells[0]) +
          (finalVal === SAFE ? '为空' : '是雷');
        if (!last.opts.letters.has(finalCells[0]) ||
            stripHtml(last.title).trim() !== expectedTitle) return false;
      }
    }
    return true;
  }

  function cardProof(number, entries, records, premises, references) {
    return {
      number,
      scope: 'root',
      role: 'derive',
      atoms: entries.map(entry => entry.step.op),
      conclusions: records.map(record => ({ ...record.ref })),
      premises,
      cardReferences: references.slice(),
      recordIndices: entries.map(entry => entry.index),
    };
  }

  function validateCards(proof, analysis, cards) {
    const merged = analysis.consumerOp === P.OP_EMPTY;
    if (!Array.isArray(cards) || cards.length !== (merged ? 1 : 2))
      return false;
    const covered = cards.flatMap(card => card.recordIndices || []);
    const expected = Array.from({ length: analysis.replay.entries.length },
      (_, index) => index);
    if (!same(covered, expected) ||
        new Set(covered).size !== covered.length) return false;
    for (let i = 0; i < cards.length; i++) {
      const card = cards[i];
      if (!card || card.scope !== 'root' || card.role !== 'derive' ||
          !Array.isArray(card.recordIndices) || !card.recordIndices.length ||
          !plain(card.proof) || !(card.number >= 1) ||
          !same(card.proof.recordIndices, card.recordIndices) ||
          !same(card.proof.atoms, card.recordIndices.map(index =>
            analysis.replay.entries[index].step.op)) ||
          !card.opts.clueBadges.has(analysis.clue.cell)) return false;
      const plainTitle = stripHtml(card.title).trim();
      if (!plainTitle || /[?？]\s*$/.test(plainTitle) ||
          BANNED.test(plainTitle + stripHtml(card.text) + stripHtml(card.figureCaption)))
        return false;
    }
    if (analysis.source &&
        !cards.find(card =>
          card.recordIndices.includes(analysis.source.entry.index))
          ?.opts.clueBadges.has(analysis.source.entry.step.args.clue.cell))
      return false;
    const cells = analysis.conclusions.map(item => item.cell);
    const mergedMultiConclusion = merged && cells.length > 1;
    for (const segment of analysis.segments) {
      if (segment.cells.length < 2) continue;
      const expectedColor = mergedMultiConclusion &&
        sameCells(segment.cells, cells)
        ? analysis.conclusionColor : segment.color;
      const owner = cards[0];
      if (!segment.cells.every(cell => owner.opts.regionColors.has(cell)))
        return false;
      const colors = new Set(segment.cells.map(cell =>
        owner.opts.regionColors.get(cell)));
      if (colors.size !== 1 || [...colors][0] !== expectedColor) return false;
    }
    const final = cards.at(-1);
    if (cells.length === 1) {
      if (!final.opts.letters.has(cells[0]) ||
          final.opts.letters.get(cells[0]) !== 'A') return false;
      const expectedTitle = cells[0] === proof.target.cell
        ? `A${analysis.consumerOp === P.OP_EMPTY ? '为空' : '是雷'}` : null;
      if (!expectedTitle || stripHtml(final.title).trim() !== expectedTitle)
        return false;
    } else {
      if (!cells.every(cell => final.opts.regionColors.has(cell)))
        return false;
      const colors = new Set(cells.map(cell => final.opts.regionColors.get(cell)));
      if (colors.size !== 1) return false;
      const color = [...colors][0];
      if (color !== analysis.conclusionColor) return false;
      const region = View.PROOF_REGION_NAMES[color];
      const expectedTitle = region +
        (analysis.consumerOp === P.OP_EMPTY ? '全为空' : '全是雷');
      if (!region || stripHtml(final.title).trim() !== expectedTitle) return false;
    }
    const entries = analysis.replay.entries;
    if (merged) {
      if (!sameState(cards[0].before, entries[0].before) ||
          !sameState(cards[0].after, analysis.consumer.after) ||
          !sameState(cards[0].after, analysis.replay.trace.after) ||
          cards[0].before[proof.target.cell] !== UNK ||
          cards[0].after[proof.target.cell] !== proof.target.value) return false;
    } else {
      if (!sameState(cards[0].before, entries[0].before) ||
          !sameState(cards[0].after, analysis.allocation.after) ||
          !sameState(cards[1].before, analysis.consumer.before) ||
          !sameState(cards[1].after, analysis.consumer.after) ||
          !sameState(cards[1].after, analysis.replay.trace.after) ||
          cards[0].after[proof.target.cell] !== UNK ||
          cards[1].after[proof.target.cell] !== proof.target.value) return false;
    }
    return true;
  }

  function boundReserved(group, analysis) {
    let remainder = null;
    if (group.kind === 'bounds') remainder = group.infos[1];
    else if (group.kind === 'bound' && group.infos[0].ruleType === 'remainder')
      remainder = group.infos[0];
    const reserved = [];
    if (!remainder) return reserved;
    const prefixIndex = analysis.prefix.findIndex(item =>
      item.entry === remainder.entry);
    const segment = analysis.segments.find(item =>
      item.basis?.kind === 'derived' && item.basis.producerIndex === prefixIndex);
    const basisColor = segment?.basis?.cardColor || null;
    if (segment && remainder.bound.cells.length > 1 &&
        remainder.bound.cells.every(cell => segment.cells.includes(cell))) {
      reserved.push({ cells: remainder.bound.cells.slice(), color: basisColor });
    }
    const used = new Set(basisColor ? [basisColor] : []);
    for (const part of remainder.parts) {
      if (part.body.cells.length <= 1) continue;
      const color = PART_COLORS.find(item => !used.has(item));
      if (!color) break;
      used.add(color);
      reserved.push({ cells: part.body.cells.slice(), color });
    }
    return reserved;
  }

  function renderDerived(proof, analysis, options = {}) {
    if (!validateInputBinding(proof, analysis.replay.trace, options.input))
      return null;
    analysis.inputBound = true;
    const writer = options.writer || View.createProofWriter(proof);
    const start = Number.isInteger(options.number) && options.number > 0
      ? options.number : 1;
    const plan = deriveCardPlan(analysis, start);
    const references = derivedCardReferences(analysis, plan);
    const cards = [], items = [];
    const addCard = (group, index, reserved, css, describe) => {
      const records = groupRecords(analysis, group);
      const assignments = group.entries.flatMap(entryAssignments);
      const card = writer.card({
        number: group.number,
        before: group.entries[0].before.slice(),
        conclusions: assignments.map(({ cell, val }) => ({ cell, val })),
        reserved,
        css,
        describe,
      });
      card.before = group.entries[0].before.slice();
      card.scope = 'root';
      card.role = 'derive';
      card.recordIndices = group.entries.map(entry => entry.index);
      card.proof = derivedCardProof(group.number, group.entries, records,
        externalPremises(group.entries, records), references[index], assignments);
      cards.push(card);
      items.push({ entries: group.entries.slice(), card });
    };
    plan.groups.forEach((group, index) => {
      if (group.kind === 'bounds' || group.kind === 'bound') {
        addCard(group, index, boundReserved(group, analysis),
          'p-segment-groups-card p-segment-bound-card',
          api => boundGroupContent(api, analysis, group, plan));
        return;
      }
      if (group.kind === 'segments-empty' || group.kind === 'segments') {
        const reserved = analysis.segments
          .filter(segment => segment.cells.length > 1)
          .map(segment => ({ cells: segment.cells.slice(), color: segment.color }));
        addCard(group, index, reserved,
          'p-segment-groups-card p-segment-premise-card',
          api => allocationDerivedContent(api, analysis, plan,
            group.kind === 'segments-empty'));
        return;
      }
      if (group.kind === 'consumer') {
        const cells = analysis.consumerConclusions.map(item => item.cell);
        const reserved = cells.length > 1
          ? [{ cells: cells.slice(), color: analysis.conclusionColor }] : [];
        addCard(group, index, reserved,
          'p-segment-groups-card p-segment-conclusion-card',
          api => consumerDerivedContent(api, analysis, plan));
        return;
      }
      if (group.kind === 'suffix') {
        const info = group.infos[0];
        const cells = info.conclusions.map(item => item.cell);
        const reserved = cells.length > 1
          ? [{ cells: cells.slice(), color: analysis.conclusionColor }] : [];
        addCard(group, index, reserved,
          'p-segment-groups-card p-segment-conclusion-card',
          api => suffixContent(api, analysis, info, plan));
      }
    });
    if (!validateDerivedCards(proof, analysis, cards, items, plan)) return null;
    const html = writer.html(proof, cards, options.assumedCells || []);
    const text = writer.text(cards);
    if (!html || !text || /\u0001|\u0002/.test(html + text)) return null;
    return {
      writer, analysis, replay: analysis.replay, items, cards,
      before: cards.map(card => card.before.slice()),
      after: cards.map(card => card.after.slice()),
      recordIndices: cards.map(card => card.recordIndices.slice()),
      html, text, inputBound: true,
    };
  }

  function render(proof, trace, options = {}) {
    try {
      const analysis = analyze(proof, trace);
      if (!analysis) return null;
      if (analysis.derivedPrefix)
        return renderDerived(proof, analysis, options);
      const writer = options.writer || View.createProofWriter(proof);
      const start = Number.isInteger(options.number) && options.number > 0
        ? options.number : 1;
      const second = start + 1;
      const allocationEntries = [
        ...(analysis.source ? [analysis.source.entry] : []),
        analysis.allocation.entry,
      ];
      const allocationRecords = [
        ...(analysis.source ? analysis.source.records : []),
        ...analysis.allocation.records,
      ];
      const cells = analysis.conclusions.map(item => item.cell);
      let cards, items;
      if (analysis.consumerOp === P.OP_EMPTY) {
        const mergedZero = cells.length > 1
          ? analysis.segments.find(segment => sameCells(segment.cells, cells))
          : null;
        const reserved = analysis.segments
          .filter(segment => segment.cells.length > 1 && segment !== mergedZero)
          .map(segment => ({
            cells: segment.cells.slice(), color: segment.color,
          }));
        if (cells.length > 1)
          reserved.push({ cells: cells.slice(), color: analysis.conclusionColor });
        const entries = analysis.replay.entries;
        const records = analysis.replay.records;
        const card = writer.card({
          number: start,
          before: entries[0].before.slice(),
          conclusions: analysis.conclusions.map(({ cell, val }) => ({ cell, val })),
          reserved,
          css: 'p-segment-groups-card p-segment-conclusion-card p-segment-merged-card',
          describe: api => emptyContent(api, analysis),
        });
        card.before = entries[0].before.slice();
        card.scope = 'root';
        card.role = 'derive';
        card.recordIndices = entries.map(entry => entry.index);
        card.proof = cardProof(start, entries, records,
          externalPremises(entries, records), []);
        cards = [card];
        items = [{ entries, card }];
      } else {
        const reserved = analysis.segments
          .filter(segment => segment.cells.length > 1)
          .map(segment => ({
            cells: segment.cells.slice(), color: segment.color,
          }));
        const first = writer.card({
          number: start,
          before: analysis.allocation.before.slice(),
          conclusions: [],
          reserved,
          css: 'p-segment-groups-card p-segment-premise-card',
          describe: api => allocationContent(api, analysis),
        });
        first.before = analysis.allocation.before.slice();
        first.scope = 'root';
        first.role = 'derive';
        first.recordIndices = allocationEntries.map(entry => entry.index);
        first.proof = cardProof(start, allocationEntries, allocationRecords,
          externalPremises(allocationEntries, allocationRecords), []);

        const finalReserved = cells.length > 1 ? [{
          cells: cells.slice(), color: analysis.conclusionColor,
        }] : [];
        const secondCard = writer.card({
          number: second,
          before: analysis.consumer.before.slice(),
          conclusions: analysis.conclusions.map(({ cell, val }) => ({ cell, val })),
          reserved: finalReserved,
          css: 'p-segment-groups-card p-segment-conclusion-card',
          describe: api => fillContent(api, analysis, start),
        });
        secondCard.before = analysis.consumer.before.slice();
        secondCard.scope = 'root';
        secondCard.role = 'derive';
        secondCard.recordIndices = [analysis.consumer.entry.index];
        secondCard.proof = cardProof(second, [analysis.consumer.entry],
          analysis.consumer.records,
          externalPremises([analysis.consumer.entry], analysis.consumer.records),
          [start]);
        cards = [first, secondCard];
        items = [
          { entries: allocationEntries, card: first },
          { entries: [analysis.consumer.entry], card: secondCard },
        ];
      }
      if (!validateCards(proof, analysis, cards)) return null;
      const html = writer.html(proof, cards, options.assumedCells || []);
      const text = writer.text(cards);
      if (!html || !text || /\u0001|\u0002/.test(html + text)) return null;
      return {
        writer, analysis, replay: analysis.replay, items, cards,
        before: cards.map(card => card.before.slice()),
        after: cards.map(card => card.after.slice()),
        recordIndices: cards.map(card => card.recordIndices.slice()),
        html, text,
      };
    } catch (_) {
      return null;
    }
  }

  return Object.freeze({
    OPS,
    handles,
    readReplay,
    analyze,
    render,
    html: (proof, trace, options) => render(proof, trace, options)?.html || '',
    text: (proof, trace, options) => render(proof, trace, options)?.text || '',
  });
});
