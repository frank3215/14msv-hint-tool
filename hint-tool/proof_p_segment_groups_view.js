/*
 * Strict reader and native cards for the four [P] segment-group atoms.
 *
 * The view always obtains a complete v2 direct trace from
 * Certificate.verifyProof, compares it with the supplied full trace, rejects
 * any unused or unsupported step, and independently rechecks every declared
 * premise, read, published fact and after-state against the frozen P module.
 * It then writes at most two reader cards through the common ProofWriter.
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
  const BANNED = /段分配|预算|名额|容量|坐标|算式|计数扣减|联立|反证|分类|假设|矛盾|undefined|NaN|\u0001|\u0002/iu;
  const CN = Object.freeze(['零', '一', '两', '三', '四']);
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
        ref.kind !== 'prop' || ref.scope !== 'root' ||
        !Number.isSafeInteger(ref.id) || ref.id < 1) return null;
    return { kind: 'prop', scope: 'root', id: ref.id };
  }

  const refKey = ref => {
    const normalized = normalizeRef(ref);
    return normalized ? JSON.stringify([
      normalized.kind, normalized.scope, normalized.id,
    ]) : null;
  };

  function normalizeReads(value) {
    if (!Array.isArray(value)) return null;
    const reads = [];
    for (const item of value) {
      if (!exactKeys(item, ['cell', 'val']) ||
          !Number.isSafeInteger(item.cell) ||
          ![UNK, SAFE, MINE].includes(item.val)) return null;
      reads.push({ cell: item.cell, val: item.val });
    }
    reads.sort((a, b) => a.cell - b.cell || a.val - b.val);
    if (new Set(reads.map(item => item.cell)).size !== reads.length) return null;
    return reads;
  }

  const COMPETING_FLAGS = Object.freeze([
    'multi', 'liar', 'wall', 'cancellation', 'cross', 'conn', 'outside',
    'quad', 'triple', 'domino', 'snake', 'balance', 'e',
  ]);

  function completeProof(proof) {
    if (!plain(proof) || proof.version !== 2 || proof.mode !== 'direct' ||
        proof.p !== true || proof.total != null ||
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
      kind: 'prop', scope: 'root', id: record.ref.id,
      content: clone(record.prop),
    }));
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

      for (let index = 0; index < replayed.steps.length; index++) {
        const entry = replayed.steps[index], step = entry?.step;
        if (!plain(entry) || !plain(step) ||
            step.kind !== 'operator' || !handles(step.op) ||
            !same(step, root.steps[index]) ||
            entry.index !== index || entry.scope !== 'root' ||
            entry.version !== 2 || !noChildren(entry.children) ||
            !noChildren(step.children) ||
            entry.provider !== 'composition' ||
            entry.variant !== step.op || entry.trust !== 'atomic' ||
            !Array.isArray(entry.before) || !vector(entry.before, n) ||
            !Array.isArray(entry.after) || !vector(entry.after, n) ||
            !sameState(entry.before, expected) ||
            !Array.isArray(entry.premises) || !Array.isArray(step.premises) ||
            !Array.isArray(entry.refs) ||
            entry.premises.length !== step.premises.length ||
            entry.refs.length !== step.premises.length ||
            !Array.isArray(entry.facts) || !Array.isArray(step.claims) ||
            entry.facts.length !== step.claims.length ||
            !Array.isArray(entry.reads) ||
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
        const snapshot = {
          st: before.slice(), facts: replaySnapshotFacts(published),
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
        const declaredReads = normalizeReads(entry.reads);
        const actualReads = normalizeReads(checked.reads);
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
            ref, key, prop: clone(claim.prop), entry, index,
          };
          published.set(key, record);
          records.push(record);
          own.push(record);
        }
        if (!sameState(after, entry.after)) fail();

        infoByEntry.set(entry, {
          entry, before, after: after.slice(), resolved,
          files: normalizedRefs, records: own,
          factsBefore: replaySnapshotFacts(new Map(
            [...published].filter(([, record]) => record.entry !== entry))),
        });
        expected = after;
      }

      if (!sameState(expected, replayed.after) ||
          expected[proof.target.cell] !== proof.target.value) fail();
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
    } catch (_) {
      return null;
    }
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

  function render(proof, trace, options = {}) {
    try {
      const analysis = analyze(proof, trace);
      if (!analysis) return null;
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
